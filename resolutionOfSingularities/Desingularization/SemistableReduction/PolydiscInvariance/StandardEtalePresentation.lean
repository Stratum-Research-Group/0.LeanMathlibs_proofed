import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTranslation
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Polynomial
universe u
variable {k : Type u} [Field k]

theorem exists_standardEtale_presentation_of_isEtaleInclusion {K : Type u} [Field K] [Algebra k K] (P A2 : Subalgebra k K) (h : P ≤ A2)
    (het : LogCharts.IsEtaleInclusion P A2 h) (p : Ideal A2) [p.IsPrime] :
    ∃ g : A2, g ∉ p ∧ ∃ (θ : K) (F G1 p1 : Polynomial P) (n : ℕ),
      F.Monic ∧ aeval θ F = 0 ∧
      aeval θ (derivative F) * aeval θ p1 = (aeval θ G1) ^ n ∧
      aeval θ G1 ≠ 0 ∧ θ ∈ away A2 (g : K) ∧ (aeval θ G1)⁻¹ ∈ away A2 (g : K) ∧
      ∀ a ∈ away A2 (g : K), ∃ (q : Polynomial P) (m : ℕ), a * (aeval θ G1) ^ m = aeval θ q := by
  let _ : Algebra P A2 := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have _ : Algebra.Etale P A2 := het
  obtain ⟨g, hgp, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := P) p
  obtain ⟨SP⟩ := hstd.nonempty_standardEtalePresentation
  have hg0 : (g : K) ≠ 0 := by
    intro h0
    apply hgp
    have : g = 0 := Subtype.ext h0
    rw [this]; exact p.zero_mem
  have hgu : IsUnit ((g : K)) := isUnit_iff_ne_zero.2 hg0
  let f0 : A2 →ₐ[P] K := { toRingHom := A2.val.toRingHom, commutes' := fun c => rfl }
  have hf0 : IsUnit (f0 g) := hgu
  let φ : Localization.Away g →ₐ[P] K := IsLocalization.Away.liftAlgHom (S := Localization.Away g) g hf0
  have hφ : ∀ b : A2, φ (algebraMap A2 (Localization.Away g) b) = b := by
    intro b
    simp [φ, f0]
  have hmem : ∀ z, φ z ∈ away A2 (g : K) := by
    intro z
    obtain ⟨⟨b, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers g) z
    obtain ⟨m, hm⟩ := s.2
    have h1 := congrArg φ hz
    rw [map_mul, hφ, hφ] at h1
    have hs : ((s : A2) : K) = (g : K) ^ m := by rw [← hm]; simp
    rw [hs] at h1
    have : φ z = (b : K) * ((g : K)⁻¹) ^ m := by
      rw [inv_pow, ← h1]; field_simp
    rw [this]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2)) (Subalgebra.pow_mem _ ?_ _)
    exact Algebra.subset_adjoin (Or.inr rfl)
  have hsurj : ∀ a ∈ away A2 (g : K), ∃ z, φ z = a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨algebraMap A2 _ ⟨x, hx⟩, hφ _⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        have hu : IsUnit (algebraMap A2 (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
        refine ⟨(hu.unit⁻¹ : (Localization.Away g)ˣ), ?_⟩
        have h2 : φ (hu.unit : Localization.Away g) * φ ((hu.unit⁻¹ : (Localization.Away g)ˣ)) = 1 := by
          rw [← map_mul]; simp
        have h3 : φ (hu.unit : Localization.Away g) = g := by simp [hφ]
        rw [h3] at h2
        field_simp
        linear_combination h2
    | algebraMap c => exact ⟨algebraMap A2 _ (algebraMap k A2 c), by rw [hφ]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨zx, rfl⟩ := hx; obtain ⟨zy, rfl⟩ := hy; exact ⟨zx + zy, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨zx, rfl⟩ := hx; obtain ⟨zy, rfl⟩ := hy; exact ⟨zx * zy, map_mul _ _ _⟩
  obtain ⟨p1, p2, n, e⟩ := SP.cond
  have hθ : ∀ q : Polynomial P, aeval (φ SP.x) q = φ (aeval SP.x q) := fun q => aeval_algHom_apply φ SP.x q
  have hF : aeval (φ SP.x) SP.f = 0 := by rw [hθ, SP.hasMap.1, map_zero]
  have hU : IsUnit (aeval (φ SP.x) SP.g) := by rw [hθ]; exact SP.hasMap.2.map φ
  refine ⟨g, hgp, φ SP.x, SP.f, SP.g, p1, n, SP.monic_f, hF, ?_, hU.ne_zero, hmem _, ?_, ?_⟩
  · have := congrArg (aeval (φ SP.x)) e
    simpa [map_add, map_mul, map_pow, hF] using this
  · obtain ⟨u, hu⟩ := SP.hasMap.2
    have : (aeval (φ SP.x) SP.g)⁻¹ = φ (u⁻¹ : (Localization.Away g)ˣ) := by
      rw [hθ, ← hu]
      have h2 : φ (u : Localization.Away g) * φ ((u⁻¹ : (Localization.Away g)ˣ)) = 1 := by
        rw [← map_mul]; simp
      exact (eq_inv_of_mul_eq_one_right h2).symm
    rw [this]; exact hmem _
  · intro a ha
    obtain ⟨z, rfl⟩ := hsurj a ha
    obtain ⟨q, m, hq⟩ := SP.exists_mul_aeval_x_g_pow_eq_aeval_x z
    refine ⟨q, m, ?_⟩
    rw [hθ, hθ, ← map_pow, ← map_mul, hq]

lemma aeval_mem_of_le {K : Type u} [Field K] [Algebra k K] {P S : Subalgebra k K} (hP : P ≤ S) {θ : K}
    (hθ : θ ∈ S) (q : Polynomial P) : aeval θ q ∈ S := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subalgebra.mul_mem _ (hP (q.coeff i).2) (Subalgebra.pow_mem _ hθ _)

lemma le_away {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (f : K) : A ≤ away A f :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

lemma monomialCoord_mem {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (i : Fin C.r) : C.x i ∈ C.R := by
  have : C.x i ∈ Desingularization.LogRegularModels.nonUnits C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  exact this.1

lemma regularCoord_mem {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (i : Fin C.c) : C.y i ∈ C.R := by
  have : C.y i ∈ Desingularization.LogRegularModels.nonUnits C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact this.1

lemma residueCoord_mem {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (i : Fin C.d) : C.W i ∈ C.R := by
  have := C.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  simpa using this.1

lemma coord_mem {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (i : C.CoordinateIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i
  · exact monomialCoord_mem C i
  · exact regularCoord_mem C i
  · exact residueCoord_mem C i

lemma coord_mem_adjoin {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (j : C.CoordinateIndex) :
    C.coord j ∈ Algebra.adjoin k (Set.range C.coord) := Algebra.subset_adjoin (Set.mem_range_self j)

lemma monomialSubalgebra_le_adjoin_coord {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (L : Desingularization.LogRegularModels.LogCoordinates C.R (boundaryIdeal C C.R))
    (hQ : ∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d)
    (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i)) (hy : ∀ i, L.y i = C.y (Fin.cast hc i))
    (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    LogCharts.monomialSubalgebra (k := k) L.e L.Q L.y L.W ≤ Algebra.adjoin k (Set.range C.coord) := by
  unfold LogCharts.monomialSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro z ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · rw [hQ] at ha
    unfold LogCharts.laurentMonomial
    rw [Units.coe_prod]
    refine Subalgebra.prod_mem _ fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, he, ← Int.toNat_of_nonneg (ha i), zpow_natCast]
    exact Subalgebra.pow_mem _ (coord_mem_adjoin C (Sum.inl (Fin.cast hr i))) _
  · rw [hy]; exact coord_mem_adjoin C (Sum.inr (Sum.inl (Fin.cast hc i)))
  · rw [hW]; exact coord_mem_adjoin C (Sum.inr (Sum.inr (Fin.cast hd i)))

theorem exists_isStandardEtale_of_logCoordinates (hB : SubalgebraSpectrumProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K}
    (C : LogCoordinateSystem η) (L : Desingularization.LogRegularModels.LogCoordinates C.R (boundaryIdeal C C.R))
    (hQ : ∀ a, a ∈ L.Q ↔ ∀ i, 0 ≤ a i) (hr : L.r = C.r) (hc : L.c = C.c) (hd : L.d = C.d)
    (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i)) (hy : ∀ i, L.y i = C.y (Fin.cast hc i))
    (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    ∃ A h, A.FG ∧ C.R ∈ Desingularization.LogRegularModels.spec A ∧ IsStandardEtale C.coord A h ∧ Desingularization.LogRegularModels.IsUnitIn C.R h := by
  obtain ⟨chart, hA0, hRA0⟩ := C.pt
  let T : Set K := insert (∏ i, C.x i) (Set.range C.coord)
  have hTfin : T.Finite := (Set.finite_range _).insert _
  have hTR : T ⊆ C.R := by
    rintro z (rfl | ⟨j, rfl⟩)
    · exact Subalgebra.prod_mem _ fun i _ => monomialCoord_mem C i
    · exact coord_mem C j
  obtain ⟨f, hfA0, hfu, hT⟩ := hB.spread hRA0 hTfin hTR
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA0 hfA0 hfu.2.1
  have hR1 : C.R ∈ Desingularization.LogRegularModels.spec (away chart f) := by rw [hspec1]; exact ⟨hRA0, hfu⟩
  have hgen : IsGeneratedOn (away chart f) (boundaryIdeal C) {∏ i, C.x i} :=
    ⟨Set.singleton_subset_iff.2 (hT (Set.mem_insert _ _)), fun _ _ => rfl⟩
  obtain ⟨s, hsA1, hsu, a0, hlog⟩ :=
    hGC K (boundaryIdeal C) (away chart f) C.R hA1 hR1 ⟨{∏ i, C.x i}, Set.finite_singleton _, hgen⟩ L
  set A2 := away (away chart f) s with hA2def
  obtain ⟨hA2, hspec2⟩ := hB.away_chart hA1 hsA1 hsu.2.1
  have hR2 : C.R ∈ Desingularization.LogRegularModels.spec A2 := by rw [hspec2]; exact ⟨hR1, hsu⟩
  have hA2R : A2 ≤ C.R := ((hB.spec_iff.1 hR2).2).1
  obtain ⟨hPA2, het⟩ := hlog.2.2.2.2.1
  obtain ⟨p, hp, hpU, -, -⟩ := hB.atPrime hA2R hR2
  obtain ⟨g, hgp, θ, F, G1, p1, n, hFm, hF, hder, hG0, hθ, hGinv, hall⟩ :=
    exists_standardEtale_presentation_of_isEtaleInclusion (LogCharts.monomialSubalgebra (k := k) L.e L.Q L.y L.W) A2 hPA2 het p
  have hgU : Desingularization.LogRegularModels.IsUnitIn C.R (g : K) := by
    by_contra hc'; exact hgp ((hpU g).2 hc')
  obtain ⟨hA, hspecA⟩ := hB.away_chart hA2 g.2 hgU.2.1
  have hRA : C.R ∈ Desingularization.LogRegularModels.spec (away A2 (g : K)) := by rw [hspecA]; exact ⟨hR2, hgU⟩
  have hAR : away A2 (g : K) ≤ C.R := ((hB.spec_iff.1 hRA).2).1
  have hPt := monomialSubalgebra_le_adjoin_coord C L hQ hr hc hd he hy hW
  have hP2 : LogCharts.monomialSubalgebra (k := k) L.e L.Q L.y L.W ≤ away A2 (g : K) := hPA2.trans (le_away _ _)
  have htA : ∀ j, C.coord j ∈ away A2 (g : K) := fun j =>
    le_away _ _ (le_away _ _ (hT (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
  set u := aeval θ G1 with hu
  have huA : u ∈ away A2 (g : K) := aeval_mem_of_le hP2 hθ G1
  have hS : LogCharts.monomialSubalgebra (k := k) L.e L.Q L.y L.W ≤ Algebra.adjoin k (insert θ (Set.range C.coord)) :=
    hPt.trans (Algebra.adjoin_mono (Set.subset_insert _ _))
  have hθS : θ ∈ Algebra.adjoin k (insert θ (Set.range C.coord)) := Algebra.subset_adjoin (Set.mem_insert _ _)
  refine ⟨away A2 (g : K), u ^ (n + 1), hA.1, hRA, ?_, ?_⟩
  · refine ⟨θ, F.map (algebraMap _ K), hFm.map _, ?_, ?_, hθ, htA, pow_ne_zero _ hG0, ?_, ?_⟩
    · intro i; rw [coeff_map]; exact hPt (F.coeff i).2
    · rw [eval_map_algebraMap]; exact hF
    · refine ⟨aeval θ p1 * u, Subalgebra.mul_mem _ (aeval_mem_of_le hS hθS _) (aeval_mem_of_le hS hθS _), ?_⟩
      rw [derivative_map, eval_map_algebraMap, pow_succ, ← hder]; ring
    · intro a ha
      obtain ⟨q, m, hq⟩ := hall a ha
      refine ⟨m, ?_⟩
      have : (u ^ (n + 1)) ^ m * a = u ^ (n * m) * aeval θ q := by rw [← hq]; ring
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (aeval_mem_of_le hS hθS _) _) (aeval_mem_of_le hS hθS _)
  · refine ⟨hAR (Subalgebra.pow_mem _ huA _), pow_ne_zero _ hG0, ?_⟩
    rw [← inv_pow]; exact hAR (Subalgebra.pow_mem _ hGinv _)

end Desingularization.SemistableReduction.CubeTranslations.LocalRingAtCenter
