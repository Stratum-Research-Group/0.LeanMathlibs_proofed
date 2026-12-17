import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialWeightPieces
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K'' : Type u} [CommRing k] [Field K''] [Algebra k K''] [FaithfulSMul k K'']

theorem exists_isUnitIn_of_isUnitIn_sum (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K''} (hR : IsLocalSubalgebra R) {ι : Type*} (s : Finset ι)
    (x : ι → K'') (hx : ∀ i ∈ s, x i ∈ R) (hu : IsUnitIn R (∑ i ∈ s, x i)) : ∃ i ∈ s, IsUnitIn R (x i) := by
  by_contra hne
  push Not at hne
  have hmem : (∑ i ∈ s, x i) ∈ spanIn R (nonUnitsIn R) :=
    Submodule.sum_mem _ (fun i hi => Submodule.subset_span ⟨hx i hi, hne i hi⟩)
  rw [hB.nonU_add hR] at hmem
  exact hmem.2 hu
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem hasWeight_zero (T : K'') (n : ℤ) : HasWeight (K' := K') T n 0 := ⟨0, by simp⟩

theorem hasWeight_add {T : K''} {n : ℤ} {x y : K''} (hx : HasWeight (K' := K') T n x) (hy : HasWeight (K' := K') T n y) :
    HasWeight (K' := K') T n (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [map_add]; ring⟩

theorem hasWeight_neg {T : K''} {n : ℤ} {x : K''} (hx : HasWeight (K' := K') T n x) : HasWeight (K' := K') T n (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, by rw [map_neg]; ring⟩

theorem hasWeight_sub {T : K''} {n : ℤ} {x y : K''} (hx : HasWeight (K' := K') T n x) (hy : HasWeight (K' := K') T n y) :
    HasWeight (K' := K') T n (x - y) := by
  rw [sub_eq_add_neg]
  exact hasWeight_add hx (hasWeight_neg hy)

theorem hasWeight_mul {T : K''} (hT : T ≠ 0) {m n : ℤ} {x y : K''} (hx : HasWeight (K' := K') T m x)
    (hy : HasWeight (K' := K') T n y) : HasWeight (K' := K') T (m + n) (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by rw [map_mul, zpow_add₀ hT]; ring⟩

theorem hasWeight_sum {T : K''} {n : ℤ} {ι : Type*} (s : Finset ι) (x : ι → K'')
    (hx : ∀ i ∈ s, HasWeight (K' := K') T n (x i)) : HasWeight (K' := K') T n (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasWeight_zero T n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWeight_add (hx a (Finset.mem_insert_self _ _)) (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)))
end

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem mem_span_piece_of_hasWeight (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}
    (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''} (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)
    (hT : Transcendental K' T) {A R₁ : Subalgebra k K''} (hA : X''.F.G.IsHomogeneous A) (hR : R₁ ∈ spec A) (w : ℤ)
    {f : K''} (hfR : f ∈ R₁) (hf : HasWeight (K' := K') T w f) :
    f ∈ Submodule.span R₁ {h | h ∈ R₁ ∧ ∃ d : Fin l → ℤ, h ∈ X''.F.G.pc (Fin.snoc d w)} := by
  classical
  have hT0 := ne_zero_of_transcendental hT
  obtain ⟨hloc, hAR, hfrac⟩ := hB.spec_iff.mp hR
  obtain ⟨a, haA, b, hbA, hbU, rfl⟩ := hfrac _ hfR
  obtain ⟨sa, ca, hca, hasum⟩ := hG.decomp hA haA
  obtain ⟨sb, cb, hcb, hbsum⟩ := hG.decomp hA hbA
  set J : Finset ℤ := sb.image (fun e => e (Fin.last l)) ∪ sa.image (fun e => e (Fin.last l) - w) with hJ
  set bj : ℤ → K'' := fun j => ∑ e ∈ sb with e (Fin.last l) = j, cb e with hbj
  set aj : ℤ → K'' := fun j => ∑ e ∈ sa with e (Fin.last l) - w = j, ca e with haj
  have hb_eq : b = ∑ j ∈ J, bj j := by
    rw [hbsum]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun e he => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun e => e (Fin.last l)) he)) _).symm
  have ha_eq : a = ∑ j ∈ J, aj j := by
    rw [hasum]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun e he => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e => e (Fin.last l) - w) he)) _).symm
  have hwb : ∀ j, HasWeight (K' := K') T j (bj j) := fun j => hasWeight_sum _ _ (fun e he => by
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := hasWeight_of_mem_piece X'' hv (hcb e).1
    rwa [h1] at h2)
  have hwa : ∀ j, HasWeight (K' := K') T (j + w) (aj j) := fun j => hasWeight_sum _ _ (fun e he => by
    have h1 : e (Fin.last l) = j + w := by have := (Finset.mem_filter.mp he).2; omega
    have h2 := hasWeight_of_mem_piece X'' hv (hca e).1
    rwa [h1] at h2)
  have hb0 : b ≠ 0 := hbU.2.1
  have hsum0 : ∑ j ∈ J, (a / b * bj j - aj j) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hb_eq, ← ha_eq, div_mul_cancel₀ a hb0, sub_self]
  have hterm := eq_zero_of_sum_eq_zero_of_hasWeight hT J (fun j => j + w) (fun i _ j _ h => by simpa using h)
    (fun j => a / b * bj j - aj j)
    (fun j _ => hasWeight_sub (by have := hasWeight_mul hT0 hf (hwb j); rwa [add_comm] at this) (hwa j)) hsum0
  have hbjR : ∀ j, bj j ∈ R₁ := fun j => Subalgebra.sum_mem _ (fun e _ => hAR (hcb e).2)
  obtain ⟨j, hjJ, hju⟩ := exists_isUnitIn_of_isUnitIn_sum hB hloc J bj (fun j _ => hbjR j) (hb_eq ▸ hbU)
  obtain ⟨e₀, he₀, hu₀⟩ := exists_isUnitIn_of_isUnitIn_sum hB hloc (sb.filter (fun e => e (Fin.last l) = j)) cb
    (fun e _ => hAR (hcb e).2) hju
  have hLe₀ : e₀ (Fin.last l) = j := (Finset.mem_filter.mp he₀).2
  have hfj : a / b = aj j / bj j := by
    rw [eq_div_iff hju.2.1]
    exact sub_eq_zero.mp (hterm j hjJ)
  rw [hfj]
  have hc0 : cb e₀ ≠ 0 := hu₀.2.1
  have hexp : aj j / bj j = ∑ e ∈ sa with e (Fin.last l) - w = j, (cb e₀ / bj j) * (ca e / cb e₀) := by
    rw [haj]
    dsimp only
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    field_simp
  rw [hexp]
  refine Submodule.sum_mem _ (fun e he => ?_)
  have hcoef : cb e₀ / bj j ∈ R₁ := by
    rw [div_eq_mul_inv]
    exact mul_mem (hAR (hcb e₀).2) hju.2.2
  have hgen : ca e / cb e₀ ∈ {h | h ∈ R₁ ∧ ∃ d : Fin l → ℤ, h ∈ X''.F.G.pc (Fin.snoc d w)} := by
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem (hAR (hca e).2) hu₀.2.2, Fin.init (e - e₀), ?_⟩
    have hL' : (e - e₀) (Fin.last l) = w := by
      have := (Finset.mem_filter.mp he).2
      simp only [Pi.sub_apply]
      omega
    rw [← hL', Fin.snoc_init_self, sub_eq_add_neg, div_eq_mul_inv]
    exact X''.F.G.mul _ _ _ _ (hca e).1 (X''.F.G.inv _ _ (hcb e₀).1)
  exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R₁) (Submodule.subset_span hgen)

theorem weightIdeal_eq_of_mem_spec (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}
    (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''} (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T)
    (hT : Transcendental K' T) {A R₁ : Subalgebra k K''} (hA : X''.F.G.IsHomogeneous A) (hR : R₁ ∈ spec A) (w : ℤ) :
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal X''.F.G w R₁ = weightIdeal (K' := K') T w R₁ := by
  apply Set.Subset.antisymm
  · intro x hx
    refine Submodule.span_mono ?_ hx
    rintro f ⟨hfR, d, hd⟩
    exact ⟨hfR, exists_eq_mul_pow_of_mem_piece_snoc X'' hv hd⟩
  · intro x hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro f ⟨hfR, hf⟩
    exact mem_span_piece_of_hasWeight hB hG X'' hv hT hA hR w hfR hf

end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem foldr_idealMul_weightIdeal_eq {j : ℕ} (G : TorusGrading k K'' (j + 1)) (T : K'') {R₁ : Subalgebra k K''}
    (h : ∀ w : ℤ, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal G w R₁ = weightIdeal (K' := K') T w R₁) (L : List ℤ) :
    L.foldr (fun l J => idealMul (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal G l) J) (fun R' => spanIn R' {1}) R₁ =
      L.foldr (fun l J => idealMul (weightIdeal (K' := K') T l) J) (fun R' => spanIn R' {1}) R₁ := by
  induction L with
  | nil => simp only [List.foldr_nil]
  | cons a t ih =>
    rw [List.foldr_cons, List.foldr_cons]
    change spanIn R₁ {f | ∃ x ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal G a R₁, ∃ y ∈ t.foldr (fun l J => idealMul (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal G l) J)
        (fun R' => spanIn R' {1}) R₁, f = x * y} =
      spanIn R₁ {f | ∃ x ∈ weightIdeal (K' := K') T a R₁, ∃ y ∈ t.foldr (fun l J => idealMul (weightIdeal (K' := K') T l) J)
        (fun R' => spanIn R' {1}) R₁, f = x * y}
    rw [h, ih]

theorem weightIdealProduct_eq_weightIdealRangeProduct {j : ℕ} (G : TorusGrading k K'' (j + 1)) (T : K'') {R₁ : Subalgebra k K''}
    (h : ∀ w : ℤ, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal G w R₁ = weightIdeal (K' := K') T w R₁) (r : ℕ) : weightIdealProduct G r R₁ = weightIdealRangeProduct (K' := K') T r R₁ := by
  unfold weightIdealProduct weightIdealRangeProduct
  exact foldr_idealMul_weightIdeal_eq G T h _

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.TranscendentalLastCoordinate
