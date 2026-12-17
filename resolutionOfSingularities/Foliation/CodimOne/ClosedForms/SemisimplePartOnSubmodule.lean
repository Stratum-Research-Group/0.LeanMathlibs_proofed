import Mathlib
import Foliation.CodimOne.ClosedForms.InvolutiveModuleLinearParts

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries Polynomial

namespace Foliation.CodimOne.ClosedForms

section Subq

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

def subquotientEnd (V W : Submodule K M) (T : Module.End K M) (hV : ∀ v ∈ V, T v ∈ V) (hW : ∀ v ∈ W, T v ∈ W) :
    Module.End K (V ⧸ W.comap V.subtype) :=
  (W.comap V.subtype).mapQ (W.comap V.subtype) (T.restrict hV) (fun x hx => by
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
    exact hW _ hx)

theorem pow_apply_mem_of_stable (V : Submodule K M) (T : Module.End K M) (hV : ∀ v ∈ V, T v ∈ V) (n : ℕ) :
    ∀ v ∈ V, (T ^ n) v ∈ V := by
  induction n with
  | zero => intro v hv; simpa using hv
  | succ n ih => intro v hv; rw [pow_succ', Module.End.mul_apply]; exact hV _ (ih v hv)

variable (V W : Submodule K M) (T : Module.End K M) (hV : ∀ v ∈ V, T v ∈ V) (hW : ∀ v ∈ W, T v ∈ W)

theorem subquotientEnd_mk (x : V) (y : V) (hy : (y : M) = T x) :
    subquotientEnd V W T hV hW (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  have : y = T.restrict hV x := Subtype.ext (by rw [hy]; rfl)
  rw [this]; rfl

theorem subquotientEnd_pow_mk (n : ℕ) (x y : V) (hy : (y : M) = (T ^ n) x) :
    (subquotientEnd V W T hV hW ^ n) (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  induction n generalizing y with
  | zero => rw [pow_zero, Module.End.one_apply]; congr 1; exact Subtype.ext (by rw [hy]; rfl)
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih ⟨(T ^ n) x, pow_apply_mem_of_stable V T hV n x x.2⟩ rfl]
    exact subquotientEnd_mk V W T hV hW _ _ (by rw [hy, pow_succ', Module.End.mul_apply])

theorem subquotientEnd_aeval_mk (p : K[X]) (x y : V) (hy : (y : M) = Polynomial.aeval T p x) :
    Polynomial.aeval (subquotientEnd V W T hV hW) p (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  induction p using Polynomial.induction_on' generalizing y with
  | add p q hp hq =>
    have hpm := SemisimplePartDerivation.aeval_mem_of_mapsTo T V hV p x x.2
    have hqm := SemisimplePartDerivation.aeval_mem_of_mapsTo T V hV q x x.2
    rw [_root_.map_add, LinearMap.add_apply, hp ⟨_, hpm⟩ rfl, hq ⟨_, hqm⟩ rfl, ← Submodule.Quotient.mk_add]
    congr 1; exact Subtype.ext (by rw [hy, _root_.map_add, LinearMap.add_apply]; rfl)
  | monomial n c =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      subquotientEnd_pow_mk V W T hV hW n x ⟨(T ^ n) x, pow_apply_mem_of_stable V T hV n x x.2⟩ rfl, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (by rw [hy, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]; rfl)

theorem subquotient_mk_eq_zero_iff (x : V) : (Submodule.Quotient.mk x : V ⧸ W.comap V.subtype) = 0 ↔ (x : M) ∈ W := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

end Subq

section Good

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

local notation "𝓡" => MvPowerSeries σ K
local notation "𝓓" => Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)
local notation "𝔪" => IsLocalRing.maximalIdeal (MvPowerSeries σ K)

theorem inducesOnQuotient_aeval_module {M : Type w} [AddCommGroup M] [Module 𝓡 M] [Module K M] [IsScalarTower K 𝓡 M]
    (P : Submodule 𝓡 M) (T : Module.End K M) (τ : Module.End K (M ⧸ P)) (h : InducesOnQuotient K σ P T τ) (p : K[X]) :
    InducesOnQuotient K σ P (Polynomial.aeval T p) (Polynomial.aeval τ p) := by
  have hpow : ∀ n (m : M), (τ ^ n) (Submodule.Quotient.mk m) = Submodule.Quotient.mk ((T ^ n) m) := by
    intro n
    induction n with
    | zero => intro m; rfl
    | succ n ih => intro m; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m; rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq, Submodule.Quotient.mk_add]
  | monomial n c =>
    intro m
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, hpow, Submodule.Quotient.mk_smul]

theorem maximalIdeal_pow_zero_smul (TT : Submodule 𝓡 𝓓) : (𝔪 ^ 0 • TT : Submodule 𝓡 𝓓) = TT := by
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]

def IsAdicSemisimpleOnSubmodule (TT : Submodule 𝓡 𝓓) (S : 𝓓) : Prop :=
  (∀ n : ℕ, ∀ Y : 𝓓, Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) → ⁅S, Y⁆ ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) ∧
  (∀ n : ℕ, ∃ p : K[X], Squarefree p ∧
    ∀ Y : 𝓓, Y ∈ TT → Polynomial.aeval (LieAlgebra.ad K 𝓓 S) p Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓)) ∧
  (∀ Y : 𝓓, Y ∈ TT → ⁅S, Y⁆ ∈ (𝔪 • TT : Submodule 𝓡 𝓓))

theorem isAdicSemisimpleOnSubmodule_of_adicJordan [IsAlgClosed K] [CharZero K] {TT : Submodule 𝓡 𝓓} {ι : Type*} [Fintype ι] {b : ι → 𝓓}
    (hinv : ∀ D : 𝓓, D ∈ TT → ∀ E : 𝓓, E ∈ TT → ⁅D, E⁆ ∈ TT) (hm : ∀ Y : 𝓓, Y ∈ TT → ∀ f, Y f ∈ 𝔪)
    (hb : IsBasisOfDerivationSubmodule K TT b) (hli : LinearIndependent K (fun j => linearPartMatrix K (b j)))
    (hc : ∀ i j, Commute (linearPartMatrix K (b i)) (linearPartMatrix K (b j)))
    (X₀ : 𝓓) (hXT : X₀ ∈ TT) (S N : 𝓓) (hJ : IsAdicJordanDecomposition K X₀.toLinearMap S.toLinearMap N.toLinearMap) :
    IsAdicSemisimpleOnSubmodule TT S := by
  have hXm : ∀ f ∈ 𝔪, X₀ f ∈ 𝔪 := fun f _ => hm X₀ hXT f
  obtain ⟨-, hBC, -, -⟩ := derivation_jordanDecomposition.{u, v, 0} K σ X₀ hXm
  obtain ⟨-, -, hc2, hc3⟩ := hBC S N hJ
  have hX : X₀ = S + N := Derivation.ext fun f => LinearMap.congr_fun hJ.1 f
  have G1 : ∀ n : ℕ, ∀ Y : 𝓓, Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) → ⁅S, Y⁆ ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) := fun n =>
    hc3 ((𝔪 ^ n • TT : Submodule 𝓡 𝓓).restrictScalars K) (Foliation.CodimOne.ClosedForms.isAdicClosed_restrictScalars_of_moduleFinite _)
      (fun Y hY => Foliation.CodimOne.ClosedForms.lie_mem_maximalIdeal_pow_smul_of_involutive TT hinv X₀ hXT hXm n Y hY)
  have G0 : ∀ Y : 𝓓, Y ∈ TT → ⁅S, Y⁆ ∈ TT := fun Y hY => by
    have := G1 0 Y (by rwa [maximalIdeal_pow_zero_smul]); rwa [maximalIdeal_pow_zero_smul] at this
  have hNlie : ∀ Y : 𝓓, ⁅N, Y⁆ = ⁅X₀, Y⁆ - ⁅S, Y⁆ := fun Y => by rw [hX, add_lie]; abel
  have GN0 : ∀ Y : 𝓓, Y ∈ TT → ⁅N, Y⁆ ∈ TT := fun Y hY => by
    rw [hNlie]; exact sub_mem (hinv _ hXT _ hY) (G0 Y hY)
  have G2 : ∀ n : ℕ, ∃ p : K[X], Squarefree p ∧
      ∀ Y : 𝓓, Y ∈ TT → Polynomial.aeval (LieAlgebra.ad K 𝓓 S) p Y ∈ (𝔪 ^ n • TT : Submodule 𝓡 𝓓) := by
    intro n
    obtain ⟨k, hk⟩ := Foliation.CodimOne.ClosedForms.exists_pow_mem_pow_smul_of_mem_pow_smul_top TT n
    obtain ⟨τX, τS, τN, -, hτS, -, -, hss, -, -⟩ := hc2 k
    have := Foliation.CodimOne.ClosedForms.finiteDimensional_quotient_maximalIdeal_pow_smul_top (K := K) (σ := σ) 𝓓 k
    refine ⟨minpoly K τS, hss.minpoly_squarefree, fun Y hY => hk _ ?_ ?_⟩
    · exact SemisimplePartDerivation.aeval_mem_of_mapsTo _ (TT.restrictScalars K)
        (fun Y hY => by rw [LieAlgebra.ad_apply]; exact G0 Y hY) _ Y hY
    · have h1 := inducesOnQuotient_aeval_module _ (LieAlgebra.ad K 𝓓 S) τS (fun Y => by rw [hτS Y, LieAlgebra.ad_apply])
        (minpoly K τS) Y
      rw [minpoly.aeval, LinearMap.zero_apply] at h1
      exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  refine ⟨G1, G2, ?_⟩

  obtain ⟨k, hk⟩ := Foliation.CodimOne.ClosedForms.exists_pow_mem_pow_smul_of_mem_pow_smul_top TT 1
  obtain ⟨τX, τS, τN, -, hτS, hτN, -, hss, hnil, -⟩ := hc2 k
  haveI := Foliation.CodimOne.ClosedForms.finiteDimensional_quotient_maximalIdeal_pow_smul_top (K := K) (σ := σ) 𝓓 k
  have hW1 : (𝔪 ^ 1 • TT : Submodule 𝓡 𝓓) = 𝔪 • TT := by rw [pow_one]
  set V := TT.restrictScalars K with hVdef
  set W := (𝔪 • TT : Submodule 𝓡 𝓓).restrictScalars K with hWdef
  have hSV : ∀ v ∈ V, LieAlgebra.ad K 𝓓 S v ∈ V := fun v hv => by rw [LieAlgebra.ad_apply]; exact G0 v hv
  have hSW : ∀ v ∈ W, LieAlgebra.ad K 𝓓 S v ∈ W := fun v hv => by
    rw [LieAlgebra.ad_apply]; have := G1 1 v (by rw [hW1]; exact hv); rwa [hW1] at this
  have hNV : ∀ v ∈ V, LieAlgebra.ad K 𝓓 N v ∈ V := fun v hv => by rw [LieAlgebra.ad_apply]; exact GN0 v hv
  have hNW : ∀ v ∈ W, LieAlgebra.ad K 𝓓 N v ∈ W := fun v hv => by
    rw [LieAlgebra.ad_apply, hNlie]
    have h1 := Foliation.CodimOne.ClosedForms.lie_mem_maximalIdeal_pow_smul_of_involutive TT hinv X₀ hXT hXm 1 v (by rw [hW1]; exact hv)
    have h2 := G1 1 v (by rw [hW1]; exact hv)
    rw [hW1] at h1 h2
    exact sub_mem h1 h2
  have hTN : subquotientEnd V W _ hSV hSW = -subquotientEnd V W _ hNV hNW := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [subquotientEnd_mk V W _ hSV hSW x ⟨_, hSV x x.2⟩ rfl, LinearMap.neg_apply,
      subquotientEnd_mk V W _ hNV hNW x ⟨_, hNV x x.2⟩ rfl, eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add,
      subquotient_mk_eq_zero_iff]
    show ⁅S, (x : 𝓓)⁆ + ⁅N, (x : 𝓓)⁆ ∈ (𝔪 • TT : Submodule 𝓡 𝓓)
    rw [hNlie, add_sub_cancel]
    exact lie_mem_maximalIdeal_smul hinv hm hb hli hc X₀ hXT x x.2
  have hNnil : IsNilpotent (subquotientEnd V W _ hNV hNW) := by
    obtain ⟨e, he⟩ := hnil
    refine ⟨e, LinearMap.ext fun q => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [subquotientEnd_pow_mk V W _ hNV hNW e x ⟨_, pow_apply_mem_of_stable V _ hNV e x x.2⟩ rfl, LinearMap.zero_apply,
      subquotient_mk_eq_zero_iff]
    have h1 := inducesOnQuotient_aeval_module _ (LieAlgebra.ad K 𝓓 N) τN (fun Y => by rw [hτN Y, LieAlgebra.ad_apply])
      (Polynomial.X ^ e) x
    rw [_root_.map_pow, aeval_X, _root_.map_pow, aeval_X, he, LinearMap.zero_apply] at h1
    have h2 := hk _ (pow_apply_mem_of_stable V _ hNV e x x.2) ((Submodule.Quotient.mk_eq_zero _).1 h1.symm)
    rwa [hW1] at h2
  have hTss : (subquotientEnd V W _ hSV hSW).IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hss.minpoly_squarefree ?_
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem := SemisimplePartDerivation.aeval_mem_of_mapsTo _ V hSV (minpoly K τS) x x.2
    rw [subquotientEnd_aeval_mk V W _ hSV hSW _ x ⟨_, hmem⟩ rfl, LinearMap.zero_apply, subquotient_mk_eq_zero_iff]
    have h1 := inducesOnQuotient_aeval_module _ (LieAlgebra.ad K 𝓓 S) τS (fun Y => by rw [hτS Y, LieAlgebra.ad_apply])
      (minpoly K τS) x
    rw [minpoly.aeval, LinearMap.zero_apply] at h1
    have h2 := hk _ hmem ((Submodule.Quotient.mk_eq_zero _).1 h1.symm)
    rwa [hW1] at h2
  have hT0 : subquotientEnd V W _ hSV hSW = 0 :=
    Module.End.eq_zero_of_isNilpotent_isSemisimple (by rw [hTN]; exact hNnil.neg) hTss
  intro Y hY
  have := LinearMap.congr_fun hT0 (Submodule.Quotient.mk ⟨Y, hY⟩)
  rw [subquotientEnd_mk V W _ hSV hSW ⟨Y, hY⟩ ⟨_, hSV Y hY⟩ rfl, LinearMap.zero_apply, subquotient_mk_eq_zero_iff] at this
  exact (by simpa only [LieAlgebra.ad_apply] using this : ⁅S, Y⁆ ∈ W)

end Good

end Foliation.CodimOne.ClosedForms
