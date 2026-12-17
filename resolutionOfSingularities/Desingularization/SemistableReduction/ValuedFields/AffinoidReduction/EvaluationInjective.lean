import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TateAlgebraEvaluation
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

include hi hζ in
lemma card_eval (hcard : Cardinal.mk K' < Cardinal.mk (residue P))
    (hcard0 : Cardinal.aleph0 < Cardinal.mk (residue P)) :
    Cardinal.mk (quadraticField i hO ζ (K' := K')) < Cardinal.mk (residue (quadraticPolynomial hO ζ)) ∧
      Cardinal.aleph0 < Cardinal.mk (residue (quadraticPolynomial hO ζ)) := by
  have h1 : Cardinal.mk (residue P) ≤ Cardinal.mk (residue (quadraticPolynomial hO ζ)) :=
    (residue_mk_le i hi).trans (residue_mk_le (heightInclusion hO ζ).rangeRestrictField
      (norm_rangeRestrictField _ (norm_inclusion hO ζ hζ)))
  have h2 : Cardinal.mk (quadraticField i hO ζ (K' := K')) = Cardinal.mk K' :=
    Cardinal.mk_congr ((heightInclusion hO ζ).comp (i.comp K'.subtype)).rangeRestrictFieldEquiv.toEquiv.symm
  exact ⟨h2 ▸ hcard.trans_le h1, hcard0.trans_le h1⟩

include hi hζ hψ hψK in
theorem exists_bound_of_isIntegral {p : ℕ} [CharP Q p] (hMT : MinimalTateGenerators.{u}) (hMI : RootsOfUnityIntegral.{u} p)
    (hac : IsAlgClosed Q) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (hK'sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K')
    (hcard : Cardinal.mk K' < Cardinal.mk (residue P)) (hcard0 : Cardinal.aleph0 < Cardinal.mk (residue P))
    (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1)
    {s : ℕ} (b : Fin s → P) (hbA : ∀ j, b j ∈ A)
    (hspan : ∀ y ∈ A, ∃ c : Fin s → P, (∀ j, MemTateAlgebra K' w ‖y‖ (c j)) ∧ y = ∑ j, c j * b j)
    (hgE : ∀ (G : MvPolynomial (Fin m) Q) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval (translationMap ψ hwA) G))
    {s' : ℕ} (b' : Fin s' → targetRing m Q) (hb' : ∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (b' j : MvPowerSeries (Fin m) Q) ≤ 1)
    (hspanE : ∀ f : targetRing m Q, ∃ c : Fin s' → targetRing m Q,
      (∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c j : MvPowerSeries (Fin m) Q) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) Q)) ∧
      f = ∑ j, heightComparison (translationMap ψ hwA) (isIntegral_conjugate ψ hψ hwA hw) (conjugate_mem_range ψ hwA) (c j) * b' j)
    (y : A) (hy : ‖(y : P)‖ ≤ 1) :
    ∃ mk : ℕ → MvPowerSeries (Fin m) P,
      (∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1) ∧
      ∀ j, evalAt (heightWeight hO ζ (conjugate_mem_range ψ hwA)) (map ((heightInclusion hO ζ).comp i) (mk j)) =
        ((minpoly (completedField i hO ζ ψ hwA (K' := K')) (lattice hO ζ ψ y)).coeff j : H) := by
  have : CharP H p := charP_of_injective_ringHom (heightInclusion hO ζ).injective p
  have hτ := isIntegral_conjugate ψ hψ hwA hw
  have hτR := conjugate_mem_range ψ hwA
  have hι := norm_inclusion hO ζ hζ
  have hG := gaussNorm_generator hO ζ hζ hτ hτR hgE
  have hcP := card_eval i hi hO ζ hζ hcard hcard0
  have halg := evalHom_algebraMap i hi hO ζ hζ hKA ψ hψ hψK hwA hAc hw b hbA hspan y
  have hmt := tateMinpoly_apply hO ζ hζ ψ hψ hwA hMT hsph honto hw hgE b' hb' hspanE (lattice hO ζ ψ y)
    ⟨ψ y, rfl⟩ (by rw [norm_evalHom hO ζ hζ ψ hψ]; exact hy)
  set jK : K' →+* H := (heightInclusion hO ζ).comp (i.comp K'.subtype) with hjK
  have hj : ∀ x : K', ‖jK x‖ = ‖x‖ := fun x => by
    rw [hjK, RingHom.comp_apply, hι, RingHom.comp_apply, hi]; rfl
  have hle : quadraticField i hO ζ (K' := K') ≤ quadraticPolynomial hO ζ := by
    rintro _ ⟨x, rfl⟩; exact ⟨i x, rfl⟩
  have hmi := hMI H (quadraticPolynomial hO ζ) (quadraticField i hO ζ (K' := K')) (completedField i hO ζ ψ hwA) (completedPolynomial hO ζ ψ hwA) m
    (heightWeight hO ζ hτR) (lattice hO ζ ψ y) (isMaximallyComplete_fieldRange _ hι hac hsph honto) hle
    (BaseChange.range_subset_sphere jK hj hK'sph) hcP.1 hcP.2 hG rfl halg rfl hmt
  choose c hcR hcK hce using hmi
  have hpull : ∀ j, ∃ c0 : MvPowerSeries (Fin m) K', map jK c0 = c j := fun j =>
    exists_preimage jK (c j) (fun I => (hcK j I).1)
  choose c0 hc0 using hpull
  have hcoeff : ∀ j I, coeff I (c j) = (heightInclusion hO ζ).comp i (coeff I (map K'.subtype (c0 j))) := by
    intro j I; rw [← hc0 j, coeff_map, coeff_map]; rfl
  have hnorm : ∀ j I, ‖coeff I (c j)‖ = ‖coeff I (map K'.subtype (c0 j))‖ := by
    intro j I; rw [hcoeff, RingHom.comp_apply, hι, hi]
  refine ⟨fun j => map K'.subtype (c0 j), fun j => ⟨fun ε hε => ?_, fun I => ⟨?_, ?_⟩⟩, fun j => ?_⟩
  · simpa only [hnorm] using hcR j ε hε
  · rw [coeff_map]; exact (coeff I (c0 j)).2
  · rw [← hnorm]; exact (hcK j I).2
  · have : map ((heightInclusion hO ζ).comp i) (map K'.subtype (c0 j)) = c j := by
      ext I; rw [coeff_map, ← hcoeff]
    rw [this, hce j]

include hζ hψ in
lemma evalHom_injective {x y : A} (h : lattice hO ζ ψ x = lattice hO ζ ψ y) : x = y := by
  have h0 : lattice hO ζ ψ (x - y) = 0 := by rw [map_sub, h, sub_self]
  have := norm_evalHom hO ζ hζ ψ hψ (x - y)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (Subtype.ext (by simpa using (norm_eq_zero.1 this.symm)))

include hi hζ hψ hψK in
lemma aeval_relationPolynomial (hAc : IsClosed (A : Set P)) (hw : ∀ l, ‖w l‖ ≤ 1) (y : A)
    (mk : ℕ → MvPowerSeries (Fin m) P)
    (hmk : ∀ j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (mk j) ∧ ∀ I, coeff I (mk j) ∈ K' ∧ ‖coeff I (mk j)‖ ≤ 1)
    (hev : ∀ j, evalAt (heightWeight hO ζ (conjugate_mem_range ψ hwA)) (map ((heightInclusion hO ζ).comp i) (mk j)) =
      ((minpoly (completedField i hO ζ ψ hwA (K' := K')) (lattice hO ζ ψ y)).coeff j : H)) :
    ∑ j ∈ Finset.range ((minpoly (completedField i hO ζ ψ hwA (K' := K')) (lattice hO ζ ψ y)).natDegree + 1),
      evalAt w (mk j) * (y : P) ^ j = 0 := by
  set μ := minpoly (completedField i hO ζ ψ hwA (K' := K')) (lattice hO ζ ψ y) with hμ
  have hmem : ∀ j, evalAt w (mk j) ∈ A := fun j =>
    eval_mem hAc hw hwA (hmk j).1 (fun I => hKA _ ((hmk j).2 I).1)
  have hLe : ∀ j, lattice hO ζ ψ ⟨evalAt w (mk j), hmem j⟩ = (μ.coeff j : H) := fun j => by
    rw [evalHom_eval i hO ζ hζ hKA ψ hψ hψK hwA hAc hw (hmk j).1 (fun I => ((hmk j).2 I).1), hev j]
  have hsum : (∑ j ∈ Finset.range (μ.natDegree + 1), (⟨evalAt w (mk j), hmem j⟩ : A) * y ^ j) = 0 := by
    apply evalHom_injective hO ζ hζ ψ hψ
    rw [map_sum, map_zero]
    have := minpoly.aeval (completedField i hO ζ ψ hwA (K' := K')) (lattice hO ζ ψ y)
    rw [← hμ, Polynomial.aeval_eq_sum_range] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hLe, Algebra.smul_def]; rfl
  have := congrArg (fun a : A => (a : P)) hsum
  simpa using this

include hζ in
lemma map_eq_one {E : Type u} [NormedField E] (j : E →+* H) (hG : GaussLemma (quadraticPolynomial hO ζ) (heightWeight hO ζ (conjugate_mem_range ψ hwA)))
    (hj : ∀ x, j x ∈ quadraticPolynomial hO ζ) (hjn : ∀ x, ‖j x‖ = ‖x‖)
    {c : MvPowerSeries (Fin m) E} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c) (h1 : evalAt (heightWeight hO ζ (conjugate_mem_range ψ hwA)) (map j c) = 1) :
    c = 1 := by
  have h := ClosedSubfields.tateAlgebra_expansion_unique (quadraticPolynomial hO ζ) (heightWeight hO ζ (conjugate_mem_range ψ hwA)) hG (isRestricted_map j hjn hc)
    (HullDynamics.HullPoints.isRestricted_one) (fun I => by rw [coeff_map]; exact hj _)
    (fun I => by rw [coeff_one]; split_ifs; exacts [(quadraticPolynomial hO ζ).one_mem, (quadraticPolynomial hO ζ).zero_mem])
    (by rw [h1, eval_one])
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, ← map_one (MvPowerSeries.map (σ := Fin m) j), coeff_map] at this
  exact j.injective this

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
