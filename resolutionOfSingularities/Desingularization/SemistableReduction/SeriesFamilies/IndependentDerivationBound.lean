import Desingularization.SemistableReduction.SeriesFamilies.SeparatingResidueBasis
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} [Finite σ] {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.num_independent_derivations_le (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (H : DescentHypotheses τ z ξ π) [IsLocalRing z] (c : Desingularization.LogRegularModels.LogCoordinates ξ (π ξ)) (E : Set K)
    (hEs : ∀ f ∈ E, MapsToUnitMultiple z τ f) (hEz : E ⊆ Desingularization.LogRegularModels.nonUnits z) (hEξ : ∀ a ∈ c.Q, a ≠ 0 → laurentMonomial c.e a ∈ Desingularization.LogRegularModels.spanIn ξ E)
    {N : ℕ} (D : Fin N → z → ResidueField z) (hP : ∀ j, IsDerivationAlong (IsScalarTower.toAlgHom k z (ResidueField z)) (D j))
    (hkill : ∀ j, ∀ f : z, (f : K) ∈ E → D j f = 0)
    (hind : ∀ a : Fin N → ResidueField z, (∀ f, ∑ j, a j * D j f = 0) → a = 0) :
    N ≤ c.c + c.d := by
  classical
  by_contra hlt
  push Not at hlt
  have : IsDomain (MvPowerSeries σ (ResidueField z)) := NoZeroDivisors.to_isDomain _
  let ι : MvPowerSeries σ (ResidueField z) →ₐ[k] FractionRing (MvPowerSeries σ (ResidueField z)) :=
    IsScalarTower.toAlgHom k _ _
  have hιinj : Function.Injective ι := IsFractionRing.injective _ _
  have hιa : ∀ x, ι x = algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField z))) x := fun x => rfl
  let Φ := ι.comp (residueSeriesAlgHom (σ := σ) H.keep)
  have hres0 : ∀ x : z, (x : K) ∈ Desingularization.LogRegularModels.nonUnits z → residue z x = 0 := fun x hx => by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]; exact hx.2
  have hresU : ∀ x : z, Desingularization.LogRegularModels.IsUnitIn z (x : K) → residue z x ≠ 0 := fun x hx => by
    rw [ne_eq, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not, ← hB.isU_iff]; exact hx
  have hΦ : ∀ b : z, Desingularization.LogRegularModels.IsUnitIn ξ (b : K) → Φ b ≠ 0 := by
    intro b hb h0
    obtain ⟨d, hd⟩ := (H.gen.2 b b.2).mp hb
    have h1 : residueSeriesAlgHom (σ := σ) H.keep b = 0 := hιinj (by rw [map_zero]; exact h0)
    have h2 := congrArg (coeff d) h1
    rw [coeff_residueSeriesAlgHom, map_zero] at h2
    exact hresU (coeffInSubalgebra H.keep b d) hd h2
  have hΦ0 : ∀ b : z, ¬ Desingularization.LogRegularModels.IsUnitIn ξ (b : K) → Φ b = 0 := by
    intro b hb
    have : residueSeriesAlgHom (σ := σ) H.keep b = 0 := by
      ext d
      rw [coeff_residueSeriesAlgHom, map_zero]
      refine hres0 _ ⟨(coeffInSubalgebra H.keep b d).2, fun hu => hb ((H.gen.2 b b.2).mpr ⟨d, hu⟩)⟩
    simp [Φ, this]
  obtain ⟨Ψ, hΨrep, hext⟩ := exists_extension_to_localization (H.isLocalizationOf hB) Φ hΦ
  let δ : Fin N → z → FractionRing (MvPowerSeries σ (ResidueField z)) := fun j f => ι (transportedDerivation H.keep (D j) f)
  have hδ : ∀ j, IsDerivationAlong Φ (δ j) := by
    intro j
    have h := isDerivationAlong_transportedDerivation (σ := σ) H.keep (hP j)
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · simp only [δ, h.add, map_add]
    · simp only [δ, h.leib, map_add, map_mul]; rfl
    · simp only [δ, h.const, map_zero]
  choose Δ hΔ hΔincl using fun j => hext (δ j) (hδ j)
  have hunit1 : Desingularization.LogRegularModels.IsUnitIn ξ ((1 : z) : K) := ⟨one_mem ξ, one_ne_zero, by simp⟩
  have hΨincl : ∀ f : z, Ψ (Subalgebra.inclusion (H.le hB) f) = Φ f := fun f => by
    rw [hΨrep _ f 1 hunit1 (by simp), map_one, div_one]
  have hΨ0 : ∀ x : ξ, (x : K) ∈ Desingularization.LogRegularModels.nonUnits ξ → Ψ x = 0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := (H.isLocalizationOf hB).2 x x.2
    rw [hΨrep x ⟨a, ha⟩ ⟨b, hb⟩ hbu hab]
    have : ¬ Desingularization.LogRegularModels.IsUnitIn ξ a := fun hau => hx.2 (by rw [hab]; exact isUnit_div hau hbu)
    rw [hΦ0 ⟨a, ha⟩ this, zero_div]
  have hΨu : ∀ x : ξ, Desingularization.LogRegularModels.IsUnitIn ξ (x : K) → Ψ x ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := (H.isLocalizationOf hB).2 x x.2
    rw [hΨrep x ⟨a, ha⟩ ⟨b, hb⟩ hbu hab]
    have : Desingularization.LogRegularModels.IsUnitIn ξ a := by
      have : a = (x : K) * b := by rw [hab]; field_simp [hbu.2.1]
      rw [this]; exact isUnit_mul hx hbu
    exact div_ne_zero (hΦ ⟨a, ha⟩ this) (hΦ ⟨b, hb⟩ hbu)
  have hEgen : ∀ e ∈ E, ∃ he : e ∈ z, Φ ⟨e, he⟩ = 0 ∧ ∀ j, δ j ⟨e, he⟩ = 0 := by
    intro e he
    have hez : e ∈ z := (hEz he).1
    obtain ⟨u, hu, -, hτ⟩ := hEs e he
    have hcz : ∀ d, coeffInSubalgebra H.keep ⟨e, hez⟩ d = ⟨e, hez⟩ * ⟨coeff d u, hu d⟩ := fun d => by
      apply Subtype.ext; simp [coeffInSubalgebra, hτ, coeff_C_mul]
    have hre : residue z ⟨e, hez⟩ = 0 := hres0 _ (hEz he)
    refine ⟨hez, ?_, fun j => ?_⟩
    · have : residueSeriesAlgHom (σ := σ) H.keep ⟨e, hez⟩ = 0 := by
        ext d; rw [coeff_residueSeriesAlgHom, hcz, map_mul, hre, zero_mul, map_zero]
      simp [Φ, this]
    · have : transportedDerivation (σ := σ) H.keep (D j) ⟨e, hez⟩ = 0 := by
        ext d
        rw [coeff_transportedDerivation, hcz, (hP j).leib, map_zero]
        simp only [IsScalarTower.coe_toAlgHom']
        rw [show algebraMap z (ResidueField z) ⟨e, hez⟩ = residue z ⟨e, hez⟩ from rfl, hre,
          hkill j ⟨e, hez⟩ he, zero_mul, mul_zero, add_zero]
      simp [δ, this]
  have hspanE : ∀ g ∈ Desingularization.LogRegularModels.spanIn ξ E, ∀ hg : g ∈ ξ, Ψ ⟨g, hg⟩ = 0 ∧ ∀ j, Δ j ⟨g, hg⟩ = 0 := by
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
      have hxξ : x ∈ ξ := span_subset_subalgebra (fun f hf => (H.le hB) (hEz hf).1) hx
      have hyξ : y ∈ ξ := span_subset_subalgebra (fun f hf => (H.le hB) (hEz hf).1) hy
      have : (⟨x + y, hxy⟩ : ξ) = ⟨x, hxξ⟩ + ⟨y, hyξ⟩ := rfl
      rw [this, map_add, (ihx hxξ).1, (ihy hyξ).1, add_zero]
      exact ⟨rfl, fun j => by rw [(hΔ j).add, (ihx hxξ).2 j, (ihy hyξ).2 j, add_zero]⟩
    | smul r x hx ihx =>
      intro hrx
      have hxξ : x ∈ ξ := span_subset_subalgebra (fun f hf => (H.le hB) (hEz hf).1) hx
      have : (⟨r • x, hrx⟩ : ξ) = r * ⟨x, hxξ⟩ := rfl
      rw [this, map_mul, (ihx hxξ).1, mul_zero]
      exact ⟨rfl, fun j => by rw [(hΔ j).leib, (ihx hxξ).1, (ihx hxξ).2 j, mul_zero, zero_mul, add_zero]⟩
  have hWξ : ∀ i, c.W i ∈ ξ := fun i => by
    have := (c.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)).1
    rwa [MvPolynomial.aeval_X] at this
  have hyξ : ∀ l, c.y l ∈ ξ := fun l => by
    have : c.y l ∈ Desingularization.LogRegularModels.nonUnits ξ := by rw [c.maxl]; exact subset_span _ _ (Or.inr ⟨l, rfl⟩)
    exact this.1
  let vec : Fin N → (Fin c.d ⊕ Fin c.c → FractionRing (MvPowerSeries σ (ResidueField z))) :=
    fun j => Sum.elim (fun i => Δ j ⟨c.W i, hWξ i⟩) (fun l => Δ j ⟨c.y l, hyξ l⟩)
  have hnot : ¬ LinearIndependent (FractionRing (MvPowerSeries σ (ResidueField z))) vec := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let Λ : ξ → FractionRing (MvPowerSeries σ (ResidueField z)) := fun x => ∑ j, g j * Δ j x
  have hΛ : IsDerivationAlong Ψ Λ := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · simp only [Λ, (hΔ _).add, mul_add, Finset.sum_add_distrib]
    · simp only [Λ, (hΔ _).leib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [Λ, (hΔ _).const, mul_zero, Finset.sum_const_zero]
  have hgv : ∀ s, ∑ j, g j * vec j s = 0 := fun s => by
    have := congrFun hg s
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hΛ0 := eq_zero_of_vanishes_on_logCoord c Ψ hΨ0 hΨu Λ hΛ (fun i h => hgv (Sum.inl i)) (fun l h => hgv (Sum.inr l))
    (fun a ha ha0 h => by
      simp only [Λ]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [((hspanE _ (hEξ a ha ha0) h).2 j), mul_zero])
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPowerSeries σ (ResidueField z))) (Finset.univ.image g)
  have hbj := fun j => hb (g j) (Finset.mem_image_of_mem g (Finset.mem_univ j))
  choose μ hμ using hbj
  have hbne : algebraMap _ (FractionRing (MvPowerSeries σ (ResidueField z))) (b : MvPowerSeries σ (ResidueField z)) ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero b.2) (hιinj (by rw [map_zero]; exact h))
  have hμ' : ∀ j, ι (μ j) = algebraMap _ _ (b : MvPowerSeries σ (ResidueField z)) * g j := fun j => by
    rw [hιa, hμ j, Algebra.smul_def]
  have hsumμ : ∀ f : z, ∑ j, μ j * transportedDerivation H.keep (D j) f = 0 := by
    intro f
    apply hιinj
    have h := hΛ0 (Subalgebra.inclusion (H.le hB) f)
    simp only [Λ, hΔincl] at h
    rw [map_sum, map_zero]
    simp only [map_mul, hμ']
    rw [show (∑ j, algebraMap _ _ (b : MvPowerSeries σ (ResidueField z)) * g j * ι (transportedDerivation H.keep (D j) f)) =
      algebraMap _ _ (b : MvPowerSeries σ (ResidueField z)) * ∑ j, g j * δ j f by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    simp [h]
  have hμne : μ ≠ 0 := by
    intro h0
    have := hμ' j0
    rw [h0, Pi.zero_apply, map_zero] at this
    exact hj0 ((mul_eq_zero.mp this.symm).resolve_left hbne)
  obtain ⟨a, ha, hasum⟩ := exists_ne_zero_sum_mul_constantCoeff_eq_zero μ hμne (fun j f => transportedDerivation H.keep (D j) f) hsumμ
  apply ha
  apply hind
  intro f
  have := hasum f
  simpa only [coeff_zero_transportedDerivation_of_isDeformation H.move] using this

end
end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
