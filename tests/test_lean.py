"""Tests for the Lean bridge (riemann_lab.lean_bridge). The parser and numerics tests always run;
the build/audit test runs only where `lake` is installed and lean/ has been built."""
import pytest

from riemann_lab import lean_bridge as B

SAMPLE = """'RiemannLab.mellin_g' depends on axioms: [propext, Classical.choice, Quot.sound]
'RiemannLab.blowup_limit' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'RiemannLab.scale_identity' does not depend on any axioms
"""


def test_parse_axioms():
    ax = B.parse_axioms(SAMPLE)
    assert ax["RiemannLab.mellin_g"] == {"propext", "Classical.choice", "Quot.sound"}
    assert "sorryAx" in ax["RiemannLab.blowup_limit"]
    assert ax["RiemannLab.scale_identity"] == set()


def _full(sorry_in=()):
    ax = {n: set(B.STANDARD_AXIOMS) for n in B.PROVED}
    ax.update({n: set(B.STANDARD_AXIOMS) | {"sorryAx"} for n in B.OPEN})
    for n in sorry_in:
        ax[n] = ax[n] | {"sorryAx"}
    return ax


def test_classify_accepts_expected_split():
    r = B.classify(_full())
    assert r["ok"] and set(r["proved"]) == set(B.PROVED) and set(r["open"]) == set(B.OPEN)


def test_classify_rejects_sorry_in_proved():
    r = B.classify(_full(["RiemannLab.mellin_Mt"]))
    assert not r["ok"] and any("mellin_Mt" in p for p in r["problems"])


def test_classify_rejects_stale_open_list_and_extra_axioms(monkeypatch):
    monkeypatch.setattr(B, "OPEN", {"RiemannLab.some_open": "stated with sorry"})
    ax = _full()
    ax["RiemannLab.some_open"] = set(B.STANDARD_AXIOMS)
    ax["RiemannLab.mellin_g"] = ax["RiemannLab.mellin_g"] | {"RiemannLab.myAxiom"}
    r = B.classify(ax)
    assert not r["ok"] and len(r["problems"]) == 2


def test_no_open_theorem_left():
    assert B.OPEN == {}
    assert "RiemannLab.blowup_limit" in B.PROVED and "RiemannLab.zeroExpansion_of_GRH" in B.PROVED


def test_numerics_shifted_euler_integral():
    for s in (-0.5, -0.9 + 1j, -0.1 - 2j):
        assert B.mellin_g_numeric(s)["rel_err"] < 1e-20
    assert B.K_numeric(-0.5)["rel_err"] < 1e-15


def test_numerics_scale_identity():
    assert B.scale_identity_numeric(3.0, -0.4 + 2j) < 1e-13


def test_lean_Mt_is_M_minus_inverse_L1():
    from riemann_lab import hecke, hlr
    chi = hecke.primitive_characters(5)[1]
    ser = hlr.Series(chi, 0, xmax=10)
    x = 2.0
    assert abs(B.Mt_direct(chi, x) - (complex(ser(x)) - complex(hlr.inv_L1(chi)))) < 1e-9


@pytest.mark.skipif(B.find_lake() is None or not (B.LEAN_DIR / ".lake" / "build").exists(),
                    reason="lake not installed or lean/ not built")
def test_lean_audit():
    r = B.audit()
    assert r["ok"], r["problems"]


def test_parse_axioms_primed_name():
    ax = B.parse_axioms("'RiemannLab.grh_of_finiteNorms'' depends on axioms: [propext, Quot.sound]\n")
    assert ax["RiemannLab.grh_of_finiteNorms'"] == {"propext", "Quot.sound"}


def _fake_run(monkeypatch, out, code=0):
    import types
    monkeypatch.setattr(B, "find_lake", lambda: "lake")
    monkeypatch.setattr(B, "_run", lambda *a, **k: types.SimpleNamespace(returncode=code, stdout=out, stderr=""))


def test_audit_fails_on_missing_unlisted_and_exit_code(monkeypatch):
    good = "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in B.PROVED)
    _fake_run(monkeypatch, good)
    assert B.audit()["ok"]
    _fake_run(monkeypatch, good, code=1)
    assert not B.audit()["ok"]
    _fake_run(monkeypatch, "")
    assert not B.audit()["ok"]
    _fake_run(monkeypatch, good.split("\n", 1)[1])                 # first name missing
    assert not B.audit()["ok"]
    _fake_run(monkeypatch, good + "'RiemannLab.stray' depends on axioms: [sorryAx]\n")
    assert not B.audit()["ok"]


def test_audit_refuses_stale_build_and_unparsed_lines(monkeypatch):
    import types
    good = "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in B.PROVED)
    monkeypatch.setattr(B, "find_lake", lambda: "lake")
    monkeypatch.setattr(B, "_run", lambda cmd, *a, **k: types.SimpleNamespace(
        returncode=3 if "--no-build" in cmd else 0, stdout=good, stderr=""))
    res = B.audit()                                                # the .olean files are stale: no PASS
    assert not res["ok"] and "out of date" in res["problems"][0]
    monkeypatch.setattr(B, "PROVED", {n: v for n, v in list(B.PROVED.items())[1:]} if isinstance(B.PROVED, dict)
                        else list(B.PROVED)[1:])
    _fake_run(monkeypatch, good.split("\n", 1)[1])                 # one `#print axioms` result was not parsed
    assert not B.audit()["ok"]


def test_build_reports_sorry_warning(monkeypatch):
    _fake_run(monkeypatch, "warning: RiemannLab/Foo.lean:3:8: declaration uses `sorry`\n")  # Lake's log format
    b = B.build()
    assert b["sorry_files"] == ["RiemannLab/Foo.lean"] and not b["ok"]
    _fake_run(monkeypatch, "Build completed successfully.\n")
    assert B.build()["ok"]
