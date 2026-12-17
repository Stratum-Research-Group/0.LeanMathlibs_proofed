import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PullbackUniqueness
open MvPowerSeries Topology
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_subst_le_of_integral {ι τ : Type} [Fintype ι] {a : ι → MvPowerSeries τ P}
    (ha1 : ∀ i I, ‖coeff I (a i)‖ ≤ 1) (ha0 : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries ι P}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) :
    ‖coeff e (subst a f)‖ ≤ C := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  have hp : ∀ b : ι, ∀ k : ℕ, ∀ e', ‖coeff e' (a b ^ k)‖ ≤ 1 := by
    intro b k
    induction k with
    | zero => intro e'; rw [pow_zero, coeff_one]; split_ifs <;> simp
    | succ k ihk =>
      intro e'
      rw [pow_succ]
      simpa using norm_coeff_mul_le zero_le_one zero_le_one ihk (ha1 b) e'
  have hprod : ∀ e', ‖coeff e' (d.prod fun s k => a s ^ k)‖ ≤ 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => intro e'; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
    | insert b s hb ih =>
      intro e'
      rw [Finset.prod_insert hb]
      simpa using norm_coeff_mul_le zero_le_one zero_le_one (hp b (d b)) ih e'
  simpa using mul_le_mul (hf d) (hprod e) (norm_nonneg _) hC

lemma hasBoundedCoeffs_subst_of_integral {ι τ : Type} [Fintype ι] {a : ι → MvPowerSeries τ P}
    (ha1 : ∀ i I, ‖coeff I (a i)‖ ≤ 1) (ha0 : ∀ i, constantCoeff (a i) = 0) {f : MvPowerSeries ι P}
    (hf : IsBounded f) : IsBounded (subst a f) :=
  ⟨supNorm f, norm_coeff_subst_le_of_integral ha1 ha0 (supNorm_nonneg f) (norm_coeff_le_supNorm hf)⟩

lemma hasBoundedCoeffs_map {τ : Type} (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : MvPowerSeries τ P}
    (hf : IsBounded f) : IsBounded (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma supNorm_map {τ : Type} (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries τ P) :
    supNorm (map g f) = supNorm f := by
  unfold supNorm
  congr 1
  ext I
  rw [coeff_map, hg]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σY : Type} {j : ℕ} {K : Type u} [CommRing K]
  (φ : bounded (Fin j) P →+* bounded σY P) (ψ : K →+* bounded σY P)

noncomputable def baseRing : Subring (bounded σY P) := Subring.closure (Set.range φ ∪ Set.range ψ)

noncomputable def seriesValuationRing : Subring (bounded σY P) := (baseRing φ ψ).topologicalClosure

lemma integerSubring_le : baseRing φ ψ ≤ seriesValuationRing φ ψ := Subring.le_topologicalClosure _

lemma coordinateChange_mem (c : bounded (Fin j) P) : φ c ∈ baseRing φ ψ := Subring.subset_closure (Or.inl ⟨c, rfl⟩)
lemma correctionMap_mem (g : K) : ψ g ∈ baseRing φ ψ := Subring.subset_closure (Or.inr ⟨g, rfl⟩)

theorem mem_integerSubring_iff {x : bounded σY P} (hx : x ∈ baseRing φ ψ) :
    ∃ (s : ℕ) (c : Fin s → bounded (Fin j) P) (g : Fin s → K), x = ∑ i, φ (c i) * ψ (g i) := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨g, rfl⟩
    · exact ⟨1, fun _ => c, fun _ => 1, by simp⟩
    · exact ⟨1, fun _ => 1, fun _ => g, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | one => exact ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, c, g, rfl⟩ := hx
    obtain ⟨s', c', g', rfl⟩ := hy
    refine ⟨s + s', Fin.append c c', Fin.append g g', ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  | neg x _ hx =>
    obtain ⟨s, c, g, rfl⟩ := hx
    exact ⟨s, fun i => -c i, g, by simp [Finset.sum_neg_distrib]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, c, g, rfl⟩ := hx
    obtain ⟨s', c', g', rfl⟩ := hy
    let e := (finProdFinEquiv : Fin s × Fin s' ≃ Fin (s * s'))
    refine ⟨s * s', fun i => c (e.symm i).1 * c' (e.symm i).2,
      fun i => g (e.symm i).1 * g' (e.symm i).2, ?_⟩
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul]
    ring

variable [CompleteSpace P] [Fintype σY]

theorem action_equiv (Hb : bounded σY P →+* bounded σY P) (hiso : ∀ f, ‖Hb f‖ = ‖f‖)
    (hψ : ∀ g, Hb (ψ g) = ψ g) (hin : ∀ c, ∃ c', Hb (φ c) = φ c')
    (hon : ∀ c', ∃ c, Hb (φ c) = φ c') :
    ∃ H : seriesValuationRing φ ψ ≃+* seriesValuationRing φ ψ, ∀ f, (H f : bounded σY P) = Hb f := by
  have hI : Isometry Hb := AddMonoidHomClass.isometry_of_norm Hb hiso
  have hR : baseRing φ ψ ≤ (baseRing φ ψ).comap Hb := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨g, rfl⟩)
    · obtain ⟨c', hc'⟩ := hin c
      show Hb (φ c) ∈ baseRing φ ψ
      rw [hc']
      exact coordinateChange_mem φ ψ c'
    · show Hb (ψ g) ∈ baseRing φ ψ
      rw [hψ]
      exact correctionMap_mem φ ψ g
  have hmaps : ∀ f ∈ seriesValuationRing φ ψ, Hb f ∈ seriesValuationRing φ ψ := fun f hf =>
    map_mem_closure hI.continuous hf fun x hx => hR hx
  let H0 : seriesValuationRing φ ψ →+* seriesValuationRing φ ψ :=
    (Hb.comp (seriesValuationRing φ ψ).subtype).codRestrict (seriesValuationRing φ ψ) fun f => hmaps f f.2
  have hinj : Function.Injective H0 := fun a b hab => by
    apply Subtype.ext
    exact hI.injective (congrArg Subtype.val hab)
  have hsurj : Function.Surjective H0 := by
    have hcl : IsClosed ((seriesValuationRing φ ψ).map Hb : Set (bounded σY P)) := by
      rw [Subring.coe_map]
      exact hI.isClosedEmbedding.isClosedMap _ (Subring.isClosed_topologicalClosure _)
    have hle : seriesValuationRing φ ψ ≤ (seriesValuationRing φ ψ).map Hb := by
      refine Subring.topologicalClosure_minimal _ ?_ hcl
      refine Subring.closure_le.2 ?_
      rintro _ (⟨c', rfl⟩ | ⟨g, rfl⟩)
      · obtain ⟨c, hc⟩ := hon c'
        exact ⟨φ c, integerSubring_le φ ψ (coordinateChange_mem φ ψ c), hc⟩
      · exact ⟨ψ g, integerSubring_le φ ψ (correctionMap_mem φ ψ g), hψ g⟩
    intro y
    obtain ⟨x, hx, hxy⟩ := hle y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact ⟨RingEquiv.ofBijective H0 ⟨hinj, hsurj⟩, fun f => rfl⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra
