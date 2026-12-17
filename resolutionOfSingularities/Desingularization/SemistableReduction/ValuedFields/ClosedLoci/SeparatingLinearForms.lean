import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AutomorphismInvariance
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

section
variable {P : Type u} [Field P]

lemma coeff_linearPolynomial {j : ℕ} (v : Fin j → P) (l0 : Fin j) :
    (∑ l : Fin j, Polynomial.C (v l) * Polynomial.X ^ (l : ℕ)).coeff l0 = v l0 := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l0]
  · simp
  · intro l _ hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun h => hl (Fin.ext h.symm)
  · simp

lemma exists_separating_linear [Infinite P] {j : ℕ} (V : Finset (Fin j → P)) (hV : ∀ v ∈ V, v ≠ 0) :
    ∃ ℓ : Fin j → P, ∀ v ∈ V, ∑ l, ℓ l * v l ≠ 0 := by
  classical
  let q : (Fin j → P) → Polynomial P := fun v => ∑ l : Fin j, Polynomial.C (v l) * Polynomial.X ^ (l : ℕ)
  have hq : ∀ v ∈ V, q v ≠ 0 := by
    intro v hv h0
    apply hV v hv
    funext l
    have := coeff_linearPolynomial v l
    simp only [q] at h0
    rw [h0, Polynomial.coeff_zero] at this
    exact this.symm
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V.biUnion fun v => (q v).roots.toFinset)
  refine ⟨fun l => t ^ (l : ℕ), fun v hv h0 => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨v, hv, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq v hv), Polynomial.IsRoot.def]
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isBounded_coe (p : MvPolynomial (Fin j) P) : IsBounded (p : series j P) := by
  classical
  refine ⟨∑ I ∈ p.support, ‖p.coeff I‖, fun I => ?_⟩
  rw [MvPolynomial.coeff_coe]
  by_cases hI : I ∈ p.support
  · exact Finset.single_le_sum (f := fun I => ‖p.coeff I‖) (fun _ _ => norm_nonneg _) hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

variable [CompleteSpace P]

lemma eval_prod {ι : Type*} [DecidableEq ι] {x : Fin j → P} (hx : IsInDomain x) (s : Finset ι)
    (F : ι → series j P) (h : ∀ i ∈ s, IsBounded (F i)) : evalAt x (∏ i ∈ s, F i) = ∏ i ∈ s, evalAt x (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [eval_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      eval_mul hx (h a (Finset.mem_insert_self a s)) (hasBoundedCoeffs_prod s F fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma comp_prod {ι : Type*} [DecidableEq ι] {τ : Fin j → series j P} (hτ : IsAdmissible τ) (s : Finset ι)
    (F : ι → series j P) (h : ∀ i ∈ s, IsBounded (F i)) : comparison τ (∏ i ∈ s, F i) = ∏ i ∈ s, comparison τ (F i) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_rep hτ hτ (zero_mem_disk (P := P))
  induction s using Finset.induction_on with
  | empty => simp [comp_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      comp_mul hτ' h0 h1 (h a (Finset.mem_insert_self a s)) (hasBoundedCoeffs_prod s F fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma point_identity (x : Fin j → P) : point id x = x := by funext m; exact eval_X x m

theorem separating [Infinite P] (hinv : IsAutomorphismInvariant.{u}) {Δ Γ : Set (Fin j → series j P)} {ρ : ℝ} (hΔ : FreeFiniteAction Δ ρ)
    (hΓΔ : Γ ⊆ Δ) (hΓ : FreeFiniteAction Γ ρ) {σ : Fin j → series j P} (hσ : σ ∈ Δ) (hσΓ : σ ∉ Γ) :
    ∃ f : series j P, IsBounded f ∧ (∀ γ ∈ Γ, comparison γ f = f) ∧ evalAt (point σ 0) f ≠ evalAt 0 f := by
  classical
  have hadσ := admissible_of_mem hΔ hσ
  set c := point σ 0 with hc
  have hne : ∀ γ ∈ Γ, point γ 0 ≠ c := by
    intro γ hγ heq
    obtain ⟨γi, hγi, h1, h2⟩ := inv_mem hinv hΓ hγ
    have hadγ := admissible_of_mem hΓ hγ
    have hadγi := admissible_of_mem hΓ hγi
    have hδ : comp σ γi ∈ Δ := comp_mem hΔ hσ (hΓΔ hγi)
    have h0 : ∀ m, constantCoeff (comp σ γi m) = 0 := by
      intro m
      have e : point (comp σ γi) 0 = 0 := by
        rw [point_comp hadσ hadγi zero_mem_disk, ← hc, ← heq, ← point_comp hadγ hadγi zero_mem_disk, h1, point_identity]
      have := congrFun e m
      rwa [point_zero] at this
    have hid : comp σ γi = id := hΔ.free _ hδ h0
    apply hσΓ
    have : σ = γ := by
      have e := comp_assoc hadσ hadγi hadγ
      rw [h2, comp_id] at e
      rw [e, hid, id_comp]
    rw [this]; exact hγ
  set S := hΓ.fin.toFinset with hS
  obtain ⟨ℓ, hℓ⟩ := exists_separating_linear (S.image fun γ => fun l => point γ 0 l - c l) (by
    intro v hv h0
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hv
    apply hne γ (hΓ.fin.mem_toFinset.1 hγ)
    funext l; have := congrFun h0 l; simp only [Pi.zero_apply] at this; exact sub_eq_zero.1 this)
  set φp : MvPolynomial (Fin j) P :=
    ∑ l, MvPolynomial.C (ℓ l) * (MvPolynomial.X l - MvPolynomial.C (c l)) with hφp
  set φ : series j P := (φp : series j P) with hφ
  have hφb : IsBounded φ := isBounded_coe φp
  have hφv : ∀ x, evalAt x φ = ∑ l, ℓ l * (x l - c l) := fun x => by
    rw [hφ, evalAt_coe]; simp [hφp, map_sum]
  have hb : ∀ γ ∈ S, IsBounded (comparison γ φ) := fun γ hγ =>
    isBounded_comp (admissible_of_mem hΓ (hΓ.fin.mem_toFinset.1 hγ)) hφb
  refine ⟨∏ γ ∈ S, comparison γ φ, hasBoundedCoeffs_prod _ _ hb, ?_, ?_⟩
  · intro γ' hγ'
    have had' := admissible_of_mem hΓ hγ'
    obtain ⟨γ'i, hγ'i, h1, h2⟩ := inv_mem hinv hΓ hγ'
    rw [comp_prod had' S _ hb]
    refine Finset.prod_nbij' (fun γ => comp γ' γ) (fun γ => comp γ'i γ) ?_ ?_ ?_ ?_ ?_
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ ⊢
      exact comp_mem hΓ hγ' hγ
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ ⊢
      exact comp_mem hΓ hγ'i hγ
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      show comp γ'i (comp γ' γ) = γ
      rw [comp_assoc (admissible_of_mem hΓ hγ'i) had' (admissible_of_mem hΓ hγ), h2, id_comp]
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      show comp γ' (comp γ'i γ) = γ
      rw [comp_assoc had' (admissible_of_mem hΓ hγ'i) (admissible_of_mem hΓ hγ), h1, id_comp]
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      exact comp_comp had' (admissible_of_mem hΓ hγ) hφb
  · have hcD : IsInDomain c := mem_disk_point hadσ zero_mem_disk
    rw [eval_prod hcD S _ hb, eval_prod zero_mem_disk S _ hb]
    have hidS : (id : Fin j → series j P) ∈ S := hΓ.fin.mem_toFinset.2 hΓ.one
    rw [Finset.prod_eq_zero hidS (by rw [eval_comp admissible_id hcD hφb, point_identity, hφv]; simp)]
    refine (Finset.prod_ne_zero_iff.2 fun γ hγ => ?_).symm
    rw [eval_comp (admissible_of_mem hΓ (hΓ.fin.mem_toFinset.1 hγ)) zero_mem_disk hφb, hφv]
    exact hℓ _ (Finset.mem_image_of_mem _ hγ)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement
