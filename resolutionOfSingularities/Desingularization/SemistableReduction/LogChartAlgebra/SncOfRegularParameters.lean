import Desingularization.SemistableReduction.LogChartAlgebra.NonnegOrthant
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing MvPolynomial
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem snc_of_span_eq_maximalIdeal [PerfectField k] (hB : SubalgebraSpectrumProperties k) (hP : DimensionFormulaAtPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
    [IsLocalRing R] (hR : IsPoint R) {m : ℕ} (z : Fin m → R) (S : Finset (Fin m))
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m)
    (hrad : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)}) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R := by
  obtain ⟨hLoc, -, -, hNoeth, hFrac, -, hEss⟩ := hB.pt hR
  have hz0 := ne_zero_of_span_eq_maximalIdeal R z hspan hdim
  have hzK : ∀ i, ((z i : R) : K) ≠ 0 := fun i h => hz0 i (Subtype.ext h)
  have hzM : ∀ i, z i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨d, W, htr, hres, hsep⟩ := exists_residue_transcendenceBasis_lift R
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  obtain ⟨h, d', hdim', hd', hsum⟩ := hP K R n hR hn
  have hhm : h = m := by rw [hdim] at hdim'; exact_mod_cast hdim'.symm
  have hdd : d' = d := by rw [htr] at hd'; exact_mod_cast hd'.symm
  set r := S.card
  set c := Sᶜ.card
  have hrc : r + c = m := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this
    exact this
  let s : Fin r → Fin m := fun i => (S.equivFin.symm i : Fin m)
  let t : Fin c → Fin m := fun j => (Sᶜ.equivFin.symm j : Fin m)
  let e : Fin r → Kˣ := fun i => Units.mk0 ((z (s i) : R) : K) (hzK _)
  let y : Fin c → K := fun j => ((z (t j) : R) : K)
  have heR : ∀ i, (e i : K) ∈ R := fun i => (z (s i)).2
  have hmono : ∀ a, ((∏ i, e i ^ a i : Kˣ) : K) = laurentMonomial e a := fun a => rfl
  have hG : ∀ a ∈ nonnegOrthant r, a ≠ 0 → laurentMonomial e a ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro a ha ha0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
    have hai1 : 1 ≤ a i := by
      have : a i ≠ 0 := by simpa using hi
      have := ha i
      omega
    set b := a - Pi.single i 1
    have hb : ∀ l, 0 ≤ b l := by
      intro l; by_cases hl : l = i
      · subst hl; simp [b]; exact hai1
      · simp [b, hl]; exact ha l
    have hab : a = Pi.single i 1 + b := by simp [b]
    have : laurentMonomial e a = ((z (s i) * ⟨laurentMonomial e b, laurentMonomial_mem_of_nonneg R e heR b hb⟩ : R) : K) := by
      rw [hab, laurentMonomial_add, laurentMonomial_single]; rfl
    rw [this, coe_mem_nonUnits_iff_mem_maximalIdeal]
    exact Ideal.mul_mem_right _ _ (hzM _)
  have hmaxl : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ nonnegOrthant r, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪
      Set.range y) := by
    apply Set.Subset.antisymm
    · rw [nonUnits_eq_image_maximalIdeal, ← hspan, ← spanIn_image_eq_image_span]
      apply spanIn_subset_of_subset_spanIn
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      apply Submodule.subset_span
      by_cases hi : i ∈ S
      · left
        refine ⟨Pi.single (S.equivFin ⟨i, hi⟩) 1, piSingle_one_nonneg _, piSingle_one_ne_zero _, ?_⟩
        rw [hmono, laurentMonomial_single]; simp [e, s]
      · right
        refine ⟨Sᶜ.equivFin ⟨i, Finset.mem_compl.2 hi⟩, ?_⟩
        simp [y, t]
    · refine (spanIn_subset_of_subset_spanIn R (T := Desingularization.LogRegularModels.nonUnits R) ?_).trans (hB.nonU_add hLoc).subset
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (hG a ha ha0)
      · exact Submodule.subset_span ((coe_mem_nonUnits_iff_mem_maximalIdeal R _).2 (hzM _))
  have hp : ((∏ i ∈ S, z i : R) : K) = ((∏ i, e i ^ (fun _ => (1 : ℤ)) i : Kˣ) : K) := by
    rw [hmono, laurentMonomial_const_one_eq_prod, ← Finset.prod_coe_sort S, ← Equiv.prod_comp S.equivFin.symm]
    push_cast
    simp [e, s]
    rfl
  have hnn : n = r + c + d := by omega
  have hdimK : Algebra.trdeg k K = ((r + c + d : ℕ) : Cardinal) := by rw [hn, hnn]
  have hbdry : ∃ a₀ ∈ nonnegOrthant r, (∀ a ∈ nonnegOrthant r, ∃ n : ℕ, n • a₀ - a ∈ nonnegOrthant r) ∧
      Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i, e i ^ a₀ i : Kˣ) : K)} :=
    ⟨fun _ => 1, fun _ => zero_le_one, exists_nsmul_one_sub_mem_nonnegOrthant, by rw [hrad, hp]⟩
  let C : Desingularization.LogRegularModels.LogCoordinates R (π R) :=
    { r := r, c := c, d := d, e := e, Q := nonnegOrthant r, y := y, W := W,
      fg := nonnegOrthant_fg r, sat := mem_nonnegOrthant_of_nsmul_mem, gen := closure_nonnegOrthant_eq_top r, maxl := hmaxl, res := hres, sep := hsep,
      dim := hdimK, bdry := hbdry }
  exact ⟨C, fun a => Iff.rfl⟩

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity
