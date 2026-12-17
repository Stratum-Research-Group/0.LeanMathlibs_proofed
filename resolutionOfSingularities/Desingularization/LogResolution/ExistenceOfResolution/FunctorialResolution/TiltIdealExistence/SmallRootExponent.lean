import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
open AlgebraicGeometry CategoryTheory NNReal IsLocalRing

universe u

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.not_mem_support_of_dim_zero {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (h0 : X.n = 0) (x : X.V) :
    x ∉ X.π.support := by
  intro hx
  haveI hreg : IsRegularLocalRing (X.V.presheaf.stalk x) := X.crs.2.2.2.2.1 x
  have hdim : ringKrullDim (X.V.presheaf.stalk x) ≤ 0 := by
    have := X.dim_le x; rw [h0] at this; exact_mod_cast this
  have hsf : (((maximalIdeal (X.V.presheaf.stalk x)).spanFinrank : ℕ) : WithBot ℕ∞) ≤ 0 := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal]; exact hdim
  have hsf0 : (maximalIdeal (X.V.presheaf.stalk x)).spanFinrank = 0 := by
    have : (((maximalIdeal (X.V.presheaf.stalk x)).spanFinrank : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
      simpa using hsf
    exact Nat.le_zero.1 (by exact_mod_cast this)
  have hm : maximalIdeal (X.V.presheaf.stalk x) = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).1 hsf0
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hpU := X.crs.2.2.2.2.2.1 ⟨V, hV⟩
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hxV).1 hx
  rw [Scheme.mem_zeroLocus_iff] at hz
  have hnb := hz _ hpU
  rw [Scheme.mem_basicOpen _ _ _ hxV, map_natCast] at hnb
  have hp0 : ((p : ℕ) : X.V.presheaf.stalk x) = 0 := by
    have h1 : ((p : ℕ) : X.V.presheaf.stalk x) ∈ maximalIdeal (X.V.presheaf.stalk x) := hnb
    rw [hm] at h1
    exact h1
  haveI hfl : Flat X.str := X.crs.2.2.2.1
  have hf := AlgebraicGeometry.Flat.stalkMap X.str x
  letI := (X.str.stalkMap x).hom.toAlgebra
  haveI : Module.Flat ((Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).presheaf.stalk (X.str.base x))
      (X.V.presheaf.stalk x) := hf
  have hpA : ((p : ℕ) : (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).presheaf.stalk (X.str.base x)) ≠ 0 := by
    intro h
    have hinj := germ_injective_of_isIntegral (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (U := ⊤) (X.str.base x) trivial
    have h2 : (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).presheaf.germ ⊤ (X.str.base x) trivial ((p : ℕ) : Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), ⊤)) = 0 := by
      rw [map_natCast]; exact h
    have h3 := hinj (h2.trans (map_zero _).symm)
    have h4 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).hom.hom h3
    rw [map_natCast, map_zero] at h4
    exact (Nat.cast_ne_zero.2 hp.out.ne_zero) h4
  have hreg' : _root_.IsRegular ((p : ℕ) : (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).presheaf.stalk (X.str.base x)) :=
    IsRegular.of_ne_zero hpA
  have hsm := Module.Flat.isSMulRegular_of_isRegular (M := X.V.presheaf.stalk x) hreg'
  have h10 : (1 : X.V.presheaf.stalk x) = 0 := by
    apply hsm
    simp only [Algebra.smul_def, map_natCast, hp0, mul_one, mul_zero, zero_mul]
  exact one_ne_zero h10

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal_top {R : Type u} [CommRing R] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (⊤ : (Spec (CommRingCat.of R)).IdealSheafData) = ⊤ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal
  have : (⊤ : (Spec (CommRingCat.of R)).IdealSheafData).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) = ⊤ := rfl
  rw [this, Ideal.map_top]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.RootExponentAtLeastTwo.{u} p := by
  intro s X χ L γ hχ O _ _ _ Vp j hj
  by_contra hlt
  push Not at hlt
  have h0 : X.n = 0 := by have := X.r0_ge; omega
  have hπtop : X.π = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, eq_bot_iff]
    intro x hx
    exact absurd hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.not_mem_support_of_dim_zero X h0 x)
  set xa : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hxa
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) xa} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact hχ.2.2.2.2.1
  rw [hπtop, Scheme.IdealSheafData.comap_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal_top] at hπ
  have h1 : (1 : χ.S ⧸ Ideal.span {χ.C.equation p}) ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) xa} := by
    rw [← hπ]; exact Submodule.mem_top
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  have h2 : b' * xa - 1 ∈ Ideal.span {χ.C.equation p} := Ideal.Quotient.eq.1 (by rw [map_mul, hb, map_one])
  obtain ⟨⟨τ₀, hL⟩, hD⟩ := hj
  set ξ := j (χ.C.equation p) with hξ
  have h3 : j (b' * xa) - 1 ∈ Ideal.span {ξ} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
    exact Ideal.mem_span_singleton'.2 ⟨j c, by rw [← map_mul, hc, map_sub, map_one]⟩
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  have h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (b' * xa)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 1 := hN.2.2.2.2.2.2.1 _ _ h3
  have hone : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 1 = 1 := by
    have := hN.1 1; rwa [map_one (WittVector.teichmuller p), map_one] at this
  let μ : WittVector p O →* ℝ≥0 := { toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ, map_one' := hone, map_mul' := hN.2.1 }
  have hμ : ∀ x, μ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := fun x => rfl
  have hxa_le : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j xa) ≤ Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rw [← hμ, hxa, map_prod, map_prod, map_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_
    rw [map_pow, map_pow, map_pow]
    by_cases hi : i ∈ χ.C.xs
    · obtain ⟨w, -, hjt⟩ := hL.1 i hi
      refine pow_le_pow_left₀ zero_le ?_ _
      rw [hjt, map_mul, hμ, hμ, hN.1]
      exact mul_le_of_le_one_right zero_le (hN.2.2.2.2.2.1 _)
    · rw [χ.C.α_zero i hi, pow_zero, pow_zero]
  have hge : 1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j xa) := by
    rw [hone, map_mul, hN.2.1] at h4
    calc (1 : ℝ≥0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j b') * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j xa) := h4.symm
      _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j xa) := mul_le_of_le_one_left zero_le (hN.2.2.2.2.2.1 _)
  exact absurd (hge.trans hxa_le) (not_le.2 hL.2.2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
