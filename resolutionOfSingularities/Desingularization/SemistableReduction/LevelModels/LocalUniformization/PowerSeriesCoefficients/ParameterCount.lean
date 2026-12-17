import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesRelation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.le_numFreeParameters_add_numResidueLifts (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (H : Hypotheses τ z ξ π) {κ : Type u} [Field κ] [Algebra vk.integer κ] (r : z →ₐ[vk.integer] κ)
    (hres0 : ∀ x : z, (x : K) ∈ nonunitsIn z → r x = 0) (hresU : ∀ x : z, IsUnitIn z (x : K) → r x ≠ 0)
    (c : LogCoordinates ξ (π ξ)) (E : Set K)
    (hEs : ∀ f ∈ E, ScalesByUnit z τ f) (hEz : E ⊆ nonunitsIn z)
    (hEξ : ∀ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t → monomialTerm c.e q ∈ span ξ E)
    {N : ℕ} (D : Fin N → z → κ) (hP : ∀ j, IsDerivationAlong r (D j))
    (hkill : ∀ j, ∀ f : z, (f : K) ∈ E → D j f = 0)
    (hind : ∀ a : Fin N → κ, (∀ f, ∑ j, a j * D j f = 0) → a = 0) :
    N ≤ c.c + c.d := by
  classical
  by_contra hlt
  push Not at hlt
  have : IsDomain (MvPowerSeries σ κ) := NoZeroDivisors.to_isDomain _
  let ι : MvPowerSeries σ κ →ₐ[vk.integer] FractionRing (MvPowerSeries σ κ) :=
    IsScalarTower.toAlgHom vk.integer _ _
  have hιinj : Function.Injective ι := IsFractionRing.injective _ _
  have hιa : ∀ x, ι x = algebraMap _ (FractionRing (MvPowerSeries σ κ)) x := fun x => rfl
  let Φ := ι.comp (residueCoeffAlgHom (σ := σ) H.keep r)
  have hΦ : ∀ b : z, IsUnitIn ξ (b : K) → Φ b ≠ 0 := by
    intro b hb h0
    obtain ⟨d, hd⟩ := (H.gen.2 b b.2).mp hb
    have h1 : residueCoeffAlgHom (σ := σ) H.keep r b = 0 := hιinj (by rw [map_zero]; exact h0)
    have h2 := congrArg (coeff d) h1
    rw [coeff_residueCoeffAlgHom, map_zero] at h2
    exact hresU (coeffInSubalgebra H.keep b d) hd h2
  have hΦ0 : ∀ b : z, ¬ IsUnitIn ξ (b : K) → Φ b = 0 := by
    intro b hb
    have : residueCoeffAlgHom (σ := σ) H.keep r b = 0 := by
      ext d
      rw [coeff_residueCoeffAlgHom, map_zero]
      refine hres0 _ ⟨(coeffInSubalgebra H.keep b d).2, fun hu => hb ((H.gen.2 b b.2).mpr ⟨d, hu⟩)⟩
    simp [Φ, this]
  obtain ⟨Ψ, hΨrep, hext⟩ := exists_extension_to_localization_with_derivations (H.isLocalizationOf hB) Φ hΦ
  let δ : Fin N → z → FractionRing (MvPowerSeries σ κ) := fun j f => ι (derivationCoeffSeries H.keep (D j) f)
  have hδ : ∀ j, IsDerivationAlong Φ (δ j) := by
    intro j
    have h := isDerivationAlong_derivationCoeffSeries (σ := σ) H.keep r (hP j)
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · simp only [δ, h.add, map_add]
    · simp only [δ, h.leib, map_add, map_mul]; rfl
    · simp only [δ, h.const, map_zero]
  choose Δ hΔ hΔincl using fun j => hext (δ j) (hδ j)
  have hunit1 : IsUnitIn ξ ((1 : z) : K) := ⟨one_mem ξ, one_ne_zero, by simp⟩
  have hΨincl : ∀ f : z, Ψ (Subalgebra.inclusion (H.le hB) f) = Φ f := fun f => by
    rw [hΨrep _ f 1 hunit1 (by simp), map_one, div_one]
  have hΨ0 : ∀ x : ξ, (x : K) ∈ nonunitsIn ξ → Ψ x = 0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := (H.isLocalizationOf hB).2 x x.2
    rw [hΨrep x ⟨a, ha⟩ ⟨b, hb⟩ hbu hab]
    have : ¬ IsUnitIn ξ a := fun hau => hx.2 (by rw [hab]; exact isUnitIn_div hau hbu)
    rw [hΦ0 ⟨a, ha⟩ this, zero_div]
  have hΨu : ∀ x : ξ, IsUnitIn ξ (x : K) → Ψ x ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := (H.isLocalizationOf hB).2 x x.2
    rw [hΨrep x ⟨a, ha⟩ ⟨b, hb⟩ hbu hab]
    have : IsUnitIn ξ a := by
      have : a = (x : K) * b := by rw [hab]; field_simp [hbu.2.1]
      rw [this]; exact isUnitIn_mul hx hbu
    exact div_ne_zero (hΦ ⟨a, ha⟩ this) (hΦ ⟨b, hb⟩ hbu)
  have hEgen : ∀ e ∈ E, ∃ he : e ∈ z, Φ ⟨e, he⟩ = 0 ∧ ∀ j, δ j ⟨e, he⟩ = 0 := by
    intro e he
    have hez : e ∈ z := (hEz he).1
    obtain ⟨u, hu, -, hτ⟩ := hEs e he
    have hcz : ∀ d, coeffInSubalgebra H.keep ⟨e, hez⟩ d = ⟨e, hez⟩ * ⟨coeff d u, hu d⟩ := fun d => by
      apply Subtype.ext; simp [coeffInSubalgebra, hτ, coeff_C_mul]
    have hre : r ⟨e, hez⟩ = 0 := hres0 _ (hEz he)
    refine ⟨hez, ?_, fun j => ?_⟩
    · have : residueCoeffAlgHom (σ := σ) H.keep r ⟨e, hez⟩ = 0 := by
        ext d; rw [coeff_residueCoeffAlgHom, hcz, map_mul, hre, zero_mul, map_zero]
      simp [Φ, this]
    · have : derivationCoeffSeries (σ := σ) H.keep (D j) ⟨e, hez⟩ = 0 := by
        ext d
        rw [coeff_derivationCoeffSeries, hcz, (hP j).leib, map_zero]
        rw [hre, hkill j ⟨e, hez⟩ he, zero_mul, mul_zero, add_zero]
      simp [δ, this]
  have hspanE : ∀ g ∈ span ξ E, ∀ hg : g ∈ ξ, Ψ ⟨g, hg⟩ = 0 ∧ ∀ j, Δ j ⟨g, hg⟩ = 0 := by
    intro g hg
    change g ∈ Submodule.span ξ E at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      intro hxξ
      obtain ⟨hez, h1, h2⟩ := hEgen x hx
      have : (⟨x, hxξ⟩ : ξ) = Subalgebra.inclusion (H.le hB) ⟨x, hez⟩ := rfl
      rw [this, hΨincl]
      exact ⟨h1, fun j => by rw [hΔincl]; exact h2 j⟩
    | zero =>
      intro h0
      have : (⟨0, h0⟩ : ξ) = 0 := rfl
      rw [this, map_zero]; exact ⟨rfl, fun j => (hΔ j).map_zero⟩
    | add x y hx hy ihx ihy =>
      intro hxy
      have hxξ : x ∈ ξ := span_subset_subalgebra_of_subset (fun f hf => (H.le hB) (hEz hf).1) hx
      have hyξ : y ∈ ξ := span_subset_subalgebra_of_subset (fun f hf => (H.le hB) (hEz hf).1) hy
      have : (⟨x + y, hxy⟩ : ξ) = ⟨x, hxξ⟩ + ⟨y, hyξ⟩ := rfl
      rw [this, map_add, (ihx hxξ).1, (ihy hyξ).1, add_zero]
      exact ⟨rfl, fun j => by rw [(hΔ j).add, (ihx hxξ).2 j, (ihy hyξ).2 j, add_zero]⟩
    | smul r x hx ihx =>
      intro hrx
      have hxξ : x ∈ ξ := span_subset_subalgebra_of_subset (fun f hf => (H.le hB) (hEz hf).1) hx
      have : (⟨r • x, hrx⟩ : ξ) = r * ⟨x, hxξ⟩ := rfl
      rw [this, map_mul, (ihx hxξ).1, mul_zero]
      exact ⟨rfl, fun j => by rw [(hΔ j).leib, (ihx hxξ).1, (ihx hxξ).2 j, mul_zero, zero_mul, add_zero]⟩
  have hWξ : ∀ i, c.W i ∈ ξ := fun i => by
    have := (c.res.1 (MvPolynomial.X i) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X i)).1
    rwa [MvPolynomial.aeval_X] at this
  have hyξ : ∀ l, c.y l ∈ ξ := fun l => by
    have : c.y l ∈ nonunitsIn ξ := by rw [c.maxl]; exact subset_span _ _ (Or.inr ⟨l, rfl⟩)
    exact this.1
  let vec : Fin N → (Fin c.d ⊕ Fin c.c → FractionRing (MvPowerSeries σ κ)) :=
    fun j => Sum.elim (fun i => Δ j ⟨c.W i, hWξ i⟩) (fun l => Δ j ⟨c.y l, hyξ l⟩)
  have hnot : ¬ LinearIndependent (FractionRing (MvPowerSeries σ κ)) vec := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let Λ : ξ → FractionRing (MvPowerSeries σ κ) := fun x => ∑ j, g j * Δ j x
  have hΛ : IsDerivationAlong Ψ Λ := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · simp only [Λ, (hΔ _).add, mul_add, Finset.sum_add_distrib]
    · simp only [Λ, (hΔ _).leib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [Λ, (hΔ _).const, mul_zero, Finset.sum_const_zero]
  have hgv : ∀ s, ∑ j, g j * vec j s = 0 := fun s => by
    have := congrFun hg s
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hΛ0 := eq_zero_of_isDerivationAlong_of_vanish_on_logCoordinates c Ψ hΨ0 hΨu Λ hΛ (fun i h => hgv (Sum.inl i)) (fun l h => hgv (Sum.inr l))
    (fun a ha ha0 hai h => by
      simp only [Λ]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [((hspanE _ (hEξ a ha ha0 hai) h).2 j), mul_zero])
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPowerSeries σ κ)) (Finset.univ.image g)
  have hbj := fun j => hb (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j))
  choose μ hμ using hbj
  have hbne : algebraMap _ (FractionRing (MvPowerSeries σ κ)) (b : MvPowerSeries σ κ) ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero b.2) (hιinj (by rw [map_zero]; exact h))
  have hμ' : ∀ j, ι (μ j) = algebraMap _ _ (b : MvPowerSeries σ κ) * g j := fun j => by
    rw [hιa, hμ j, Algebra.smul_def]
  have hsumμ : ∀ f : z, ∑ j, μ j * derivationCoeffSeries H.keep (D j) f = 0 := by
    intro f
    apply hιinj
    have h := hΛ0 (Subalgebra.inclusion (H.le hB) f)
    simp only [Λ, hΔincl] at h
    rw [map_sum, map_zero]
    simp only [map_mul, hμ']
    rw [show (∑ j, algebraMap _ _ (b : MvPowerSeries σ κ) * g j * ι (derivationCoeffSeries H.keep (D j) f)) =
      algebraMap _ _ (b : MvPowerSeries σ κ) * ∑ j, g j * δ j f by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    simp [h]
  have hμne : μ ≠ 0 := by
    intro h0
    have := hμ' j0
    rw [h0, Pi.zero_apply, map_zero] at this
    exact hj0 ((mul_eq_zero.mp this.symm).resolve_left hbne)
  obtain ⟨a, ha, hasum⟩ := exists_ne_zero_relation_coeff_zero_of_powerSeries_relation μ hμne (fun j f => derivationCoeffSeries H.keep (D j) f) hsumμ
  apply ha
  apply hind
  intro f
  have := hasum f
  simpa only [coeff_zero_derivationCoeffSeries_of_isDeformationMap H.move] using this

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
