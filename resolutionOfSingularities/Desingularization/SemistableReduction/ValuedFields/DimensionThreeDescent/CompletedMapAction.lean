import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.CompletedTensorMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (Pc L1 : Subfield G.E)
  (hPc : ∀ x, x ∈ Pc ↔ ∃ c, x = G.ψ (algebraMap P G.O c))
  (hL : ∀ x, x ∈ L1 ↔ ∃ h, x = G.ψ ⟨T.Φ h, (G.O_eq _).2 (hasBoundedCoeffs_series T h)⟩)

lemma completedMap_const (c : P) : valuation T G (c ⊗ₜ (1 : K)) = G.ψ (algebraMap P G.O c) := by
  rw [completedMap_apply]
  congr 1
  apply Subtype.ext
  change multiplicity T (c ⊗ₜ 1) = algebraMap P (series n P) c
  rw [seriesMap_tmul, map_one, Algebra.smul_def, mul_one]

lemma completedMap_generator (h : K) : valuation T G ((1 : P) ⊗ₜ h) = G.ψ ⟨T.Φ h, (G.O_eq _).2 (hasBoundedCoeffs_series T h)⟩ := by
  rw [completedMap_apply]
  congr 1
  apply Subtype.ext
  change multiplicity T (1 ⊗ₜ h) = T.Φ h
  rw [seriesMap_tmul, one_smul]

lemma completedMap_tmul (c : P) (h : K) : valuation T G (c ⊗ₜ h) = valuation T G (c ⊗ₜ (1 : K)) * valuation T G ((1 : P) ⊗ₜ h) := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

include hPc hL in
lemma completedMap_mem_closure (x : P ⊗[k] K) : valuation T G x ∈ Subring.closure ((Pc : Set G.E) ∪ L1) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | tmul c h =>
    rw [completedMap_tmul]
    refine Subring.mul_mem _ (Subring.subset_closure (Or.inl ?_)) (Subring.subset_closure (Or.inr ?_))
    · exact SetLike.mem_coe.mpr ((hPc _).2 ⟨c, completedMap_const T G c⟩)
    · exact SetLike.mem_coe.mpr ((hL _).2 ⟨h, completedMap_generator T G h⟩)
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

include hPc hL in
lemma range_le_subfield : ∀ y ∈ (valuation T G).range, y ∈ Pc ⊔ L1 := by
  rintro _ ⟨x, rfl⟩
  have h1 := completedMap_mem_closure T G Pc L1 hPc hL x
  have h2 : Subring.closure ((Pc : Set G.E) ∪ L1) ≤ (Pc ⊔ L1).toSubring :=
    Subring.closure_le.mpr (Set.union_subset (fun z hz => (le_sup_left : Pc ≤ Pc ⊔ L1) hz)
      (fun z hz => (le_sup_right : L1 ≤ Pc ⊔ L1) hz))
  exact h2 h1

include hPc hL in
lemma fraction_mem_subfield : ∀ z ∈ Pc ⊔ L1, ∃ a ∈ (valuation T G).range, ∃ b ∈ (valuation T G).range, z = a / b := by
  intro z hz
  have hle : Pc ⊔ L1 ≤ Subfield.closure ((Pc : Set G.E) ∪ L1) :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (fun x hx => Subfield.subset_closure (Or.inr hx))
  obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.mp (hle hz)
  have hcl : Subring.closure ((Pc : Set G.E) ∪ L1) ≤ (valuation T G).range := by
    rw [Subring.closure_le]
    rintro x (hx | hx)
    · obtain ⟨c, rfl⟩ := (hPc x).1 hx; exact ⟨_, completedMap_const T G c⟩
    · obtain ⟨h, rfl⟩ := (hL x).1 hx; exact ⟨_, completedMap_generator T G h⟩
  exact ⟨a, hcl ha, b, hcl hb, e.symm⟩
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
variable (T : AffineSemistableModels.ReductionSetting p η n 0 j) (G : GlobalFrame p n P) (Pc L1 : Subfield G.E)
  (hPc : ∀ x, x ∈ Pc ↔ ∃ c, x = G.ψ (algebraMap P G.O c))
  (hL : ∀ x, x ∈ L1 ↔ ∃ h, x = G.ψ ⟨T.Φ h, (G.O_eq _).2 (hasBoundedCoeffs_series T h)⟩)
  (Γ : Subgroup (P ≃ₐ[k] P)) (hΓ : ∀ g ∈ Γ, woundPresentation T.Φ g)

noncomputable def action : Γ →* ((Pc ⊔ L1 : Subfield G.E) ≃+* (Pc ⊔ L1 : Subfield G.E)) :=
  (extensionHom (valuation T G).range (Pc ⊔ L1) (range_le_subfield T G Pc L1 hPc hL)
    (fraction_mem_subfield T G Pc L1 hPc hL)).comp (translationHom T G Γ hΓ)

lemma smul_completedMap (g : Γ) (x : P ⊗[k] K) (hx : valuation T G x ∈ Pc ⊔ L1) :
    ((action T G Pc L1 hPc hL Γ hΓ g ⟨valuation T G x, hx⟩ : (Pc ⊔ L1 : Subfield G.E)) : G.E) =
      valuation T G (generator g.1 x) := by
  have := extendHom_algebraMap (valuation T G).range (Pc ⊔ L1) (range_le_subfield T G Pc L1 hPc hL)
    (fraction_mem_subfield T G Pc L1 hPc hL) (translationHom T G Γ hΓ g) ⟨valuation T G x, x, rfl⟩
  change _ = ((⟨valuation T G (generator g.1 x), _, rfl⟩ : (valuation T G).range) : G.E)
  rw [← twistMap_apply T G g.1 (hΓ g.1 g.2) x]
  exact this

lemma norm_smul_eq (g : Γ) (y : (Pc ⊔ L1 : Subfield G.E)) :
    ‖((action T G Pc L1 hPc hL Γ hΓ g y : (Pc ⊔ L1 : Subfield G.E)) : G.E)‖ = ‖(y : G.E)‖ := by
  obtain ⟨a, ha, b, hb, hy⟩ := fraction_mem_subfield T G Pc L1 hPc hL y y.2
  have := extendHom_div (valuation T G).range (Pc ⊔ L1) (range_le_subfield T G Pc L1 hPc hL)
    (fraction_mem_subfield T G Pc L1 hPc hL) (translationHom T G Γ hΓ g) y ⟨a, ha⟩ ⟨b, hb⟩ hy
  have e2 : action T G Pc L1 hPc hL Γ hΓ g y = extensionHom (valuation T G).range (Pc ⊔ L1)
      (range_le_subfield T G Pc L1 hPc hL) (fraction_mem_subfield T G Pc L1 hPc hL) (translationHom T G Γ hΓ g) y := rfl
  rw [e2, this, norm_div, hy, norm_div]
  change ‖((translation T G g.1 (hΓ g.1 g.2) ⟨a, ha⟩ : (valuation T G).range) : G.E)‖ /
    ‖((translation T G g.1 (hΓ g.1 g.2) ⟨b, hb⟩ : (valuation T G).range) : G.E)‖ = _
  rw [norm_twistMap, norm_twistMap]

lemma smul_lattice (g : Γ) (y : (Pc ⊔ L1 : Subfield G.E)) (hy : (y : G.E) ∈ L1) :
    action T G Pc L1 hPc hL Γ hΓ g y = y := by
  obtain ⟨h, hh⟩ := (hL _).1 hy
  have hx : valuation T G ((1 : P) ⊗ₜ h) ∈ Pc ⊔ L1 := by rw [completedMap_generator, ← hh]; exact y.2
  have e : y = ⟨valuation T G ((1 : P) ⊗ₜ h), hx⟩ := Subtype.ext (by
    show (y : G.E) = valuation T G ((1 : P) ⊗ₜ h)
    rw [completedMap_generator, hh])
  rw [e]
  apply Subtype.ext
  rw [smul_completedMap, tensorHom_tmul, map_one]

lemma smul_const (g : Γ) (c : P) (hc : valuation T G (c ⊗ₜ (1 : K)) ∈ Pc ⊔ L1) :
    ((action T G Pc L1 hPc hL Γ hΓ g ⟨_, hc⟩ : (Pc ⊔ L1 : Subfield G.E)) : G.E) =
      G.ψ (algebraMap P G.O (g.1 c)) := by
  rw [smul_completedMap, tensorHom_tmul, completedMap_const]
end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion
