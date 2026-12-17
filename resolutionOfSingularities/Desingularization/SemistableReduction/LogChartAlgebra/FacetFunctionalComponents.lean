import Desingularization.SemistableReduction.LogChartAlgebra.ComponentsOfUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {π : Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isU_laurentMonomial_div_zpow_of_isFacetFunctional {P : Subalgebra k K} {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    {a₁ : Fin r → ℤ} (ha₁ : φ a₁ = 1) (hP : ∀ a ∈ Q, φ a = 0 → Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e a)) (a : Fin r → ℤ) :
    Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e a / laurentMonomial e a₁ ^ (φ a)) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, h₁, h₂, hb⟩ := hφ.2.2 (a - φ a • a₁)
    (by rw [map_sub, map_zsmul, ha₁, smul_eq_mul, mul_one, sub_self])
  have hrw : laurentMonomial e a / laurentMonomial e a₁ ^ (φ a) = laurentMonomial e f₁ / laurentMonomial e f₂ := by
    rw [← laurentMonomial_zsmul, ← laurentMonomial_sub, ← laurentMonomial_sub, hb]
  rw [hrw]
  exact MonomialGenerators.isUnit_div (hP f₁ hf₁ h₁) (hP f₂ hf₂ h₂)

theorem laurentMonomial_mem_monomials_of_mem (h : IsEtaleLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ Desingularization.LogRegularModels.spec A) (hπ : π P ⊆ P)
    {b : Fin r → ℤ} (hb : laurentMonomial e b ∈ P) : laurentMonomial e b ∈ Desingularization.LogRegularModels.monomials π P := by
  have hAP := MonomialIdeals.le_of_mem_spec hP
  have hc := h
  obtain ⟨-, -, -, hcl, -, -, -, hn, hrad⟩ := hc
  refine ⟨hb, ConeMonomials.laurentMonomial_ne_zero e b, fun f hf => ?_⟩
  have hf' : f ∈ Desingularization.LogRegularModels.radical P (π P) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad P hP] at hf'
  obtain ⟨hfP, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top hcl b
  obtain ⟨m, hm⟩ := hn c₁ hc₁
  have ht : laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂ ∈ P :=
    mul_mem (hAP (MonomialIdeals.laurentMonomial_mem h hm)) (hAP (MonomialIdeals.laurentMonomial_mem h hc₂))
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e (c₁ - c₂) * (laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂) := by
    rw [← ConeMonomials.laurentMonomial_add, ← ConeMonomials.laurentMonomial_add]; congr 1; abel
  refine ⟨hfP, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, ht⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * (laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂)) * laurentMonomial e (c₁ - c₂) = _
  rw [mul_pow, ← ConeMonomials.laurentMonomial_nsmul, hsplit]
  ring

variable {X V : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}

theorem exists_mem_components_ord_eq_of_isFacetFunctional (hB : SubalgebraSpectrumProperties k) (hK : KrullProperty k) (hCF : LogChartFaceGeneralization k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k)
    (hGS : IsGoodModelOver X π₀ V) (h : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (φ : (Fin r → ℤ) →+ ℤ) (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hφR : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → φ a = 0) :
    ∃ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ a, ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a) = φ a := by
  have hπ : ∀ P, Desingularization.LogRegularModels.pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodModelOver hGS
  have hnn := hφ.1
  obtain ⟨a₁, ha₁Q, ha₁⟩ := hφ.2.1
  let Fm : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | a ∈ Q ∧ φ a = 0}
      add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨Q.zero_mem, map_zero φ⟩ }
  have hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fm → a ∈ Fm := by
    intro a ha b hb hab
    have h1 := hnn a ha
    have h2 := hnn b hb
    have h3 : φ a + φ b = 0 := by rw [← map_add]; exact hab.2
    exact ⟨ha, by omega⟩
  obtain ⟨R', hR'A, hRR', hR'u⟩ := hCF K (Desingularization.LogRegularModels.pullback X π₀) A r c d e Q Fm y W a₀ h (fun a ha => ha.1) hface R hR
    (fun a ha hu => ⟨ha, hφR a ha hu⟩)
  have hnot' : ¬ Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial e a₁) := fun hu => by
    have := ((hR'u a₁ ha₁Q).1 hu).2; rw [ha₁] at this; exact one_ne_zero this
  obtain ⟨ξ, hξR', hdvr, hnot⟩ := hK.ex ⟨A, h.1, hR'A⟩ ⟨laurentMonomial_mem_of_mem h hR'A ha₁Q, hnot'⟩
    (ConeMonomials.laurentMonomial_ne_zero e a₁)
  have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := hB.trans hR'A hξR'
  have hR'ξ : R' ≤ ξ := MonomialIdeals.le_of_mem_spec hξR'
  have hξV := hAV hξA
  have hUξ : ∀ a ∈ Q, φ a = 0 → Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a) := fun a ha h0 =>
    MonomialGenerators.isUnit_of_le hR'ξ ((hR'u a ha).2 ⟨ha, h0⟩)
  have hrat := isU_laurentMonomial_div_zpow_of_isFacetFunctional hφ ha₁ hUξ
  have hgM : laurentMonomial e a₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ := MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h hξA (hπ ξ) ha₁Q
  have hg : MonomialGenerators.IsMonomialGenerator (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a₁) := by
    refine ⟨hgM, hnot, fun m hm => ?_⟩
    obtain ⟨a, ha, hu⟩ := MonomialIdeals.exists_isU_div_laurentMonomial hCG hMonomialDivisorUnit h hξA hm
    have hφn : φ a = ((φ a).toNat : ℤ) := (Int.toNat_of_nonneg (hnn a ha)).symm
    refine ⟨(φ a).toNat, ?_⟩
    have h2 := hrat a
    rw [hφn, zpow_natCast] at h2
    have : m / laurentMonomial e a₁ ^ (φ a).toNat = (m / laurentMonomial e a) * (laurentMonomial e a / laurentMonomial e a₁ ^ (φ a).toNat) := by
      have := ConeMonomials.laurentMonomial_ne_zero e a
      have := ConeMonomials.laurentMonomial_ne_zero e a₁
      field_simp
    rw [this]; exact MonomialGenerators.isUnit_mul hu h2
  have hcomp : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ := by
    refine ⟨⟨hGS.2.2.2.2 ξ hξV, ?_⟩, laurentMonomial e a₁, hg.1, hg.2.1, hg.2.2⟩
    have := hdvr
    have h1 := BoundaryComponents.nonUnits_subset_radical_of_isDiscreteValuationRing hB (ξ := ξ) (f := laurentMonomial e a₁) ⟨hgM.1, hnot⟩ (ConeMonomials.laurentMonomial_ne_zero e a₁)
    exact h1.trans (BoundaryComponents.rad_subset_rad_of_subset (Set.singleton_subset_iff.mpr ⟨⟨hgM.1, hnot⟩, hgM⟩))
  exact ⟨ξ, ⟨hξV, hRR'.trans hR'ξ, hcomp⟩, fun a => MonomialGenerators.ord_eq_of_isUnit_div_zpow hg (hrat a)⟩

theorem exists_sub_eq_of_ord_nonneg (hVar : NormalVarietyProperties k) (hB : SubalgebraSpectrumProperties k) (hL : LocalMonomialOrders k) (hUnitMonomialExpMemFaceGroup : UnitMonomialExponentMemUnitFaceGroup k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hGS : IsGoodModelOver X π₀ V) (h : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (a : Fin r → ℤ)
    (hpos : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, 0 ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a)) :
    ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a₂) ∧ a = a₁ - a₂ := by
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, Desingularization.LogRegularModels.pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodModelOver hGS
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top h.2.2.2.1 a
  have hm₁ := MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h hR (hπ R) hc₁
  have hm₂ := MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h hR (hπ R) hc₂
  have hdiv := (hL.div K X π₀ V hGS R hRV (laurentMonomial e c₂) hm₂ (laurentMonomial e c₁) hm₁).2 (fun ξ hξ => by
    have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := MonomialIdeals.mem_spec_of_le_of_mem_spec hB hVar hV hR hRV hξ.1 hξ.2.1
    obtain ⟨g, hg⟩ := MonomialGenerators.exists_isMonomialGenerator_of_isBoundaryComponent hξ.2.2
    have hadd := ord_laurentMonomial_add h hπ hξA hg (c₁ - c₂) c₂
    rw [sub_add_cancel] at hadd
    have := hpos ξ hξ
    linarith)
  have hmem : laurentMonomial e (c₁ - c₂) ∈ R := by rw [laurentMonomial_sub]; exact hdiv
  obtain ⟨a', ha', hu⟩ := MonomialIdeals.exists_isU_div_laurentMonomial hCG hMonomialDivisorUnit h hR (laurentMonomial_mem_monomials_of_mem h hR (hπ R) hmem)
  rw [← laurentMonomial_sub] at hu
  obtain ⟨f₁, hf₁, f₂, hf₂, -, hu₂, hdiff⟩ := exists_sub_eq_of_isU_laurentMonomial hUnitMonomialExpMemFaceGroup h hR hu
  refine ⟨a' + f₁, Q.add_mem ha' hf₁, f₂, hf₂, hu₂, ?_⟩
  rw [add_sub_assoc, ← hdiff]; abel

end
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.FacetFunctionals
