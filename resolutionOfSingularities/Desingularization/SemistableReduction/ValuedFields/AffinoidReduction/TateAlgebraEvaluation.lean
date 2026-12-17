import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntegerLattice
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P Q H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
  {O : Subring (MvPowerSeries (Fin m) Q)} (hO : ∀ f, f ∈ O ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) (ζ : O →+* H)
  (hζ : ∀ f : O, ‖ζ f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) Q))
  {K' : Subfield P} {A : Subring P} (hKA : ∀ x ∈ K', x ∈ A)
  (ψ : A →+* targetRing m Q) (hψ : ∀ x, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((ψ x : targetRing m Q) : MvPowerSeries (Fin m) Q) = ‖(x : P)‖)
  (hψK : ∀ x (hx : x ∈ K'), ψ ⟨x, hKA x hx⟩ = algebraMap Q (targetRing m Q) (i x))
  {w : Fin m → P} (hwA : ∀ l, w l ∈ A)

noncomputable def lattice : A →+* H := (integerLattice hO ζ).comp ψ

noncomputable def quadraticField : Subfield H := ((heightInclusion hO ζ).comp (i.comp K'.subtype)).fieldRange

noncomputable def translationMap (l : Fin m) : MvPowerSeries (Fin m) Q := (ψ ⟨w l, hwA l⟩ : targetRing m Q)

lemma conjugate_mem_range (l : Fin m) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (translationMap ψ hwA l) := (ψ ⟨w l, hwA l⟩).2

include hψ in
lemma isIntegral_conjugate (hw : ∀ l, ‖w l‖ ≤ 1) (l : Fin m) : IntegralityCondition (translationMap ψ hwA l) := fun I =>
  (norm_coeff_le_supNorm (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (conjugate_mem_range ψ hwA l)) I).trans ((hψ _).trans_le (hw l))

include hζ hψ in
lemma norm_evalHom (x : A) : ‖lattice hO ζ ψ x‖ = ‖(x : P)‖ := by
  rw [lattice, RingHom.comp_apply, norm_toRange hO ζ hζ, hψ]

lemma evalHom_generator (l : Fin m) : lattice hO ζ ψ ⟨w l, hwA l⟩ = heightWeight hO ζ (conjugate_mem_range ψ hwA) l := rfl

include hψK in
lemma evalHom_baseField (x : P) (hx : x ∈ K') : lattice hO ζ ψ ⟨x, hKA x hx⟩ = heightInclusion hO ζ (i x) := by
  rw [lattice, RingHom.comp_apply, hψK x hx, toRange_apply]
  exact subst_congr hO ζ _ (coe_algebraMap (i x))

include hψK hζ hψ in
lemma evalHom_eval (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) {c : MvPowerSeries (Fin m) P}
    (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K') :
    lattice hO ζ ψ ⟨evalAt w c, eval_mem hAc hw hwA hc (fun I => hKA _ (hcK I))⟩ =
      evalAt (heightWeight hO ζ (conjugate_mem_range ψ hwA)) (map ((heightInclusion hO ζ).comp i) c) := by
  rw [map_eval hAc (lattice hO ζ ψ) (fun x => (norm_evalHom hO ζ hζ ψ hψ x).le) hw hwA hc]
  congr 1
  ext I
  rw [coeff_map_series, coeff_map, RingHom.comp_apply, ← evalHom_baseField i hO ζ hKA ψ hψK _ (hcK I)]

noncomputable def completedField : Subfield H := (Rationality (quadraticField i hO ζ (K' := K')) (heightWeight hO ζ (conjugate_mem_range ψ hwA))).topologicalClosure

include hζ hi in
lemma evalHom_mem_tateAlgebra {c : MvPowerSeries (Fin m) P} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c)
    (hcK : ∀ I, coeff I c ∈ K') {ρ : ℝ} (hρ : ∀ I, ‖coeff I c‖ ≤ ρ) :
    MemTateAlgebra (quadraticField i hO ζ (K' := K')) (heightWeight hO ζ (conjugate_mem_range ψ hwA)) ρ
      (evalAt (heightWeight hO ζ (conjugate_mem_range ψ hwA)) (map ((heightInclusion hO ζ).comp i) c)) := by
  have hj : ∀ x, ‖((heightInclusion hO ζ).comp i) x‖ = ‖x‖ := fun x => by
    rw [RingHom.comp_apply, norm_inclusion hO ζ hζ, hi]
  refine ⟨_, isRestricted_map _ hj hc, fun I => ⟨?_, ?_⟩, rfl⟩
  · rw [coeff_map]
    exact ⟨⟨coeff I c, hcK I⟩, rfl⟩
  · rw [coeff_map, hj]
    exact hρ I

include hψK hζ hψ hi in
lemma evalHom_algebraMap (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) {s : ℕ} (b : Fin s → P)
    (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (y : A) : IsAlgebraic (completedField i hO ζ ψ hwA (K' := K')) (lattice hO ζ ψ y) := by
  have hw' := norm_generator hO ζ hζ (isIntegral_conjugate ψ hψ hwA hw) (conjugate_mem_range ψ hwA)
  refine isAlgebraic_of_span _ (lattice hO ζ ψ).range (fun j => lattice hO ζ ψ ⟨b j, hbA j⟩) ?_ ⟨y, rfl⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hca⟩ := hspan a a.2
  choose cs hcsR hcsK hcse using hc
  have hcA : ∀ j, c j ∈ A := fun j => by
    rw [← hcse j]
    exact eval_mem hAc hw hwA (hcsR j) (fun I => hKA _ (hcsK j I).1)
  have ha : a = ∑ j, (⟨c j, hcA j⟩ : A) * ⟨b j, hbA j⟩ := by
    apply Subtype.ext
    rw [hca]
    simp
  rw [ha, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hmem : lattice hO ζ ψ ⟨c j, hcA j⟩ ∈ completedField i hO ζ ψ hwA (K' := K') := by
    have e : (⟨c j, hcA j⟩ : A) = ⟨evalAt w (cs j), eval_mem hAc hw hwA (hcsR j)
        (fun I => hKA _ (hcsK j I).1)⟩ := Subtype.ext (hcse j).symm
    rw [e, evalHom_eval i hO ζ hζ hKA ψ hψ hψK hwA hAc hw (hcsR j) (fun I => (hcsK j I).1)]
    apply MinimalTateAlgebra.tateAlgebra_sub_const rfl
    exact MinimalTateAlgebra.mem_tateAlgebra_of_inTateAlgebra hw' (evalHom_mem_tateAlgebra i hi hO ζ hζ ψ hwA (hcsR j)
      (fun I => (hcsK j I).1) (fun I => (hcsK j I).2))
  have key : lattice hO ζ ψ (⟨c j, hcA j⟩ * ⟨b j, hbA j⟩) =
      (⟨_, hmem⟩ : completedField i hO ζ ψ hwA (K' := K')) • lattice hO ζ ψ ⟨b j, hbA j⟩ := by
    rw [map_mul]
    rfl
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

noncomputable def quadraticPolynomial : Subfield H := (heightInclusion hO ζ).fieldRange

noncomputable def completedPolynomial : Subfield H := (Rationality (quadraticPolynomial hO ζ) (heightWeight hO ζ (conjugate_mem_range ψ hwA))).topologicalClosure

include hζ hψ in
lemma tateMinpoly_apply (hMT : MinimalTateGenerators.{u}) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hw : ∀ l, ‖w l‖ ≤ 1)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval (translationMap ψ hwA) G))
    {s : ℕ} (b : Fin s → targetRing m Q) (hb : ∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (b j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : targetRing m Q, ∃ c : Fin s → targetRing m Q,
      (∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, heightComparison (translationMap ψ hwA) (isIntegral_conjugate ψ hψ hwA hw) (conjugate_mem_range ψ hwA) (c j) * b j)
    (x : H) (hx : x ∈ (integerLattice hO ζ).range) (hx1 : ‖x‖ ≤ 1) (j : ℕ) :
    MemTateAlgebra (quadraticPolynomial hO ζ) (heightWeight hO ζ (conjugate_mem_range ψ hwA)) 1
      ((minpoly (completedPolynomial hO ζ ψ hwA) x).coeff j : completedPolynomial hO ζ ψ hwA) := by
  have hτ := isIntegral_conjugate ψ hψ hwA hw
  have hτR := conjugate_mem_range ψ hwA
  have hι := norm_inclusion hO ζ hζ
  have hmemP : ∀ a, heightInclusion hO ζ a ∈ quadraticPolynomial hO ζ := fun a => ⟨a, rfl⟩
  have hA : ∀ y ρ, MemTateAlgebra (quadraticPolynomial hO ζ) (heightWeight hO ζ hτR) ρ y → y ∈ (integerLattice hO ζ).range := by
    rintro _ ρ ⟨c, hcR, hcP, rfl⟩
    obtain ⟨c₀, rfl⟩ := exists_preimage (heightInclusion hO ζ) c (fun I => (hcP I).1)
    have hc₀ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c₀ := fun ε hε => by simpa only [coeff_map, hι] using hcR ε hε
    exact ⟨heightComparison (translationMap ψ hwA) hτ hτR ⟨c₀, hc₀⟩, toRange_comp hO ζ hζ hτ hτR _⟩
  refine hMT H (quadraticPolynomial hO ζ) (completedPolynomial hO ζ ψ hwA) (integerLattice hO ζ).range m s (heightWeight hO ζ hτR) (fun j => integerLattice hO ζ (b j))
    (isClosed_range _ hι hsph) (fun r hr => ?_) (gaussNorm_generator hO ζ hζ hτ hτR hgE) rfl
    (fun j => ⟨⟨b j, rfl⟩, by rw [norm_toRange hO ζ hζ]; exact hb j⟩) hA ?_ x hx hx1 j
  · obtain ⟨a, ha⟩ := honto r hr
    exact ⟨_, hmemP a, by rw [hι, ha]⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨c, hc, hfc⟩ := hspanE f
    refine ⟨fun j => integerLattice hO ζ (heightComparison (translationMap ψ hwA) hτ hτR (c j)), fun j => ?_, ?_⟩
    · beta_reduce
      rw [toRange_comp hO ζ hζ hτ hτR]
      refine ⟨_, isRestricted_map _ hι (c j).2, fun I => ⟨?_, ?_⟩, rfl⟩
      · rw [coeff_map]
        exact hmemP _
      · rw [coeff_map, hι, norm_toRange hO ζ hζ]
        exact (norm_coeff_le_supNorm (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (c j).2) I).trans (hc j)
    · conv_lhs => rw [hfc]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
