import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TranslationBallsOfLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Polynomial
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_monic_presentation_of_isEtaleInclusion {K : Type u} [Field K] [Algebra k K] (P A2 : Subalgebra vk.integer K) (h : P ≤ A2)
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
    change IsLocalization.Away.lift g (g := f0.toRingHom) hf0
      (algebraMap A2 (Localization.Away g) b) = (b : K)
    exact IsLocalization.Away.lift_eq g hf0 b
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
    | algebraMap c => exact ⟨algebraMap A2 _ (algebraMap vk.integer A2 c), by rw [hφ]; rfl⟩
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

lemma aeval_mem_of_le {K : Type u} [Field K] [Algebra k K] {P S : Subalgebra vk.integer K} (hP : P ≤ S) {θ : K}
    (hθ : θ ∈ S) (q : Polynomial P) : aeval θ q ∈ S := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subalgebra.mul_mem _ (hP (q.coeff i).2) (Subalgebra.pow_mem _ hθ _)

lemma le_away {K : Type u} [Field K] [Algebra k K] (A : Subalgebra vk.integer K) (f : K) : A ≤ away A f :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

lemma boundaryCoord_mem {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (i : Fin C.r) : C.x i ∈ C.R := by
  have : C.x i ∈ nonunitsIn C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact this.1

lemma interiorCoord_mem {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (i : Fin C.c) : C.y i ∈ C.R := by
  have : C.y i ∈ nonunitsIn C.R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
  exact this.1

lemma residueCoord_mem {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (i : Fin C.d) : C.W i ∈ C.R := by
  have hp : IsPrimitive vk (MvPolynomial.X i : MvPolynomial (Fin C.d) k) := by
    classical
    refine ⟨fun m => ?_, ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X', if_pos rfl, map_one]⟩⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  have := C.res.1 (MvPolynomial.X i) hp
  simpa using this.1

lemma coord_mem {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (i : C.CoordIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i | i
  · exact boundaryCoord_mem C i
  · exact interiorCoord_mem C i
  · exact residueCoord_mem C i
  · exact frameCoord_mem C i

def semistableBoundaryIdeal {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) : IdealSheaf vk K :=
  fun R' => span R' {algebraMap k K (toSemistable C).ϖ * ∏ j, (toSemistable C).x' j}

lemma monoidTermAlgebra_le_adjoin {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) {π : IdealSheaf vk K} (L : LogCoordinates C.R (π C.R))
    (hQ : ∀ q, q ∈ L.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * C.ϖ ^ q.2 i) ≤ 1) (hr : L.r = C.r) (hc : L.c = C.c + C.s)
    (hd : L.d = C.d) (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i))
    (hy : ∀ i, L.y i = Fin.append C.y C.x' (Fin.cast hc i)) (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    LogCharts.monoidTermAlgebra (k := k) L.e L.monoid L.y L.W ≤ Algebra.adjoin vk.integer (insert C.complementaryCoord (Set.range C.coord)) := by
  classical
  have hmem : ∀ z ∈ insert C.complementaryCoord (Set.range C.coord), z ∈ Algebra.adjoin vk.integer (insert C.complementaryCoord (Set.range C.coord)) :=
    fun z hz => Algebra.subset_adjoin hz
  unfold LogCharts.monoidTermAlgebra
  rw [Algebra.adjoin_le_iff]
  rintro z ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · rw [hQ] at hq
    obtain ⟨b, a⟩ := q
    obtain ⟨hb1, hbi⟩ := hq
    simp only at hb1 hbi
    have hXne : ∀ i, C.x (Fin.cast hr i) ≠ 0 := fun i => C.x_ne _
    have hPne : ∏ i, C.x (Fin.cast hr i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hXne i
    have hϖ : algebraMap k K C.ϖ ≠ 0 := (_root_.map_ne_zero _).2 C.ϖne
    have hterm : monomialTerm L.e (b, a) = algebraMap k K b * ∏ i, C.x (Fin.cast hr i) ^ a i := by
      unfold monomialTerm; simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, he]
    have hx0 : C.complementaryCoord = algebraMap k K C.ϖ / ∏ i, C.x (Fin.cast hr i) := by
      unfold FramedSemistableRing.complementaryCoord; rw [Fin.prod_congr' C.x hr]
    set n : ℕ := Finset.univ.sup (fun i => (-(a i)).toNat) with hn_def
    have hn : ∀ i, 0 ≤ a i + (n : ℤ) := fun i => by
      have h1 : (-(a i)).toNat ≤ n := Finset.le_sup (f := fun i => (-(a i)).toNat) (Finset.mem_univ i)
      have h2 := Int.self_le_toNat (-(a i))
      omega
    have hcb : vk (b * C.ϖ ^ (-(n : ℤ))) ≤ 1 := by
      by_cases h0 : n = 0
      · rw [h0]; simpa using hb1
      · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin L.r)) (by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact h0 (by rw [hn_def, hne, Finset.sup_empty]; rfl)) (fun i => (-(a i)).toNat)
        have hpos : 0 ≤ -(a i₀) := by
          by_contra hneg; push_neg at hneg
          exact h0 (by rw [hn_def, hi₀]; exact Int.toNat_of_nonpos hneg.le)
        have hcast : ((n : ℕ) : ℤ) = -(a i₀) := by rw [hn_def, hi₀]; exact Int.toNat_of_nonneg hpos
        have := hbi i₀
        rwa [show a i₀ = -(n : ℤ) by omega] at this
    have h1 : ∏ i, C.x (Fin.cast hr i) ^ (a i + (n : ℤ)) =
        (∏ i, C.x (Fin.cast hr i) ^ a i) * (∏ i, C.x (Fin.cast hr i)) ^ n := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [zpow_add₀ (hXne i), zpow_natCast]
    have h2 : C.complementaryCoord ^ n * (∏ i, C.x (Fin.cast hr i)) ^ n = algebraMap k K C.ϖ ^ n := by
      rw [← mul_pow, hx0, div_mul_cancel₀ _ hPne]
    have h3 : algebraMap k K C.ϖ ^ (-(n : ℤ)) * algebraMap k K C.ϖ ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hϖ)]
    have he1 : ∀ i, C.x (Fin.cast hr i) ^ (a i + (n : ℤ)).toNat = C.x (Fin.cast hr i) ^ (a i + (n : ℤ)) := fun i => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hn i)]
    have hz : monomialTerm L.e (b, a) = algebraMap k K (b * C.ϖ ^ (-(n : ℤ))) * C.complementaryCoord ^ n *
        ∏ i, C.x (Fin.cast hr i) ^ (a i + (n : ℤ)).toNat := by
      rw [hterm, Finset.prod_congr rfl fun i _ => he1 i, h1, map_mul, map_zpow₀]
      linear_combination (-(algebraMap k K b * ∏ i, C.x (Fin.cast hr i) ^ a i) * algebraMap k K C.ϖ ^ (-(n : ℤ))) * h2 -
        (algebraMap k K b * ∏ i, C.x (Fin.cast hr i) ^ a i) * h3
    rw [hz]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (hmem _ (Set.mem_insert _ _)) _)) ?_
    · exact Subalgebra.algebraMap_mem _ (⟨b * C.ϖ ^ (-(n : ℤ)), hcb⟩ : vk.integer)
    · exact Subalgebra.prod_mem _ fun i _ =>
        Subalgebra.pow_mem _ (hmem _ (Set.mem_insert_of_mem _ ⟨Sum.inl (Fin.cast hr i), rfl⟩)) _
  · rw [hy]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) (Fin.cast hc i)
    · rw [Fin.append_left]; exact hmem _ (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inl a), rfl⟩)
    · rw [Fin.append_right]; exact hmem _ (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr (Sum.inr b)), rfl⟩)
  · rw [hW]; exact hmem _ (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr (Sum.inl (Fin.cast hd i))), rfl⟩)

theorem exists_isStandardEtale_of_logCoordinates (hB : SpecLocalizationProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K}
    (C : FramedSemistableRing η) (L : LogCoordinates C.R (semistableBoundaryIdeal C C.R))
    (hQ : ∀ q, q ∈ L.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * C.ϖ ^ q.2 i) ≤ 1) (hr : L.r = C.r) (hc : L.c = C.c + C.s)
    (hd : L.d = C.d) (he : ∀ i, (L.e i : K) = C.x (Fin.cast hr i))
    (hy : ∀ i, L.y i = Fin.append C.y C.x' (Fin.cast hc i)) (hW : ∀ i, L.W i = C.W (Fin.cast hd i)) :
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsStandardEtale (insert C.complementaryCoord (Set.range C.coord)) C.coord A h ∧ IsUnitIn C.R h ∧ C.complementaryCoord ∈ A := by
  obtain ⟨affineChart, hA0, hRA0⟩ := C.pt
  let T : Set K := insert C.complementaryCoord (Set.range C.coord)
  have hTfin : T.Finite := (Set.finite_range _).insert _
  have hTR : T ⊆ C.R := by
    rintro z (rfl | ⟨j, rfl⟩)
    · exact C.x0
    · exact coord_mem C j
  obtain ⟨f, hfA0, hfu, hT⟩ := hB.spread hRA0 hTfin hTR
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA0 hfA0 hfu.2.1
  have hR1 : C.R ∈ spec (away affineChart f) := by rw [hspec1]; exact ⟨hRA0, hfu⟩
  have hz : algebraMap k K (toSemistable C).ϖ * ∏ j, (toSemistable C).x' j ∈ away affineChart f := by
    show algebraMap k K C.ϖ * ∏ j : Fin 0, (1 : K) ∈ away affineChart f
    rw [Fin.prod_univ_zero, mul_one]
    exact (away affineChart f).algebraMap_mem (⟨C.ϖ, C.ϖlt.le⟩ : vk.integer)
  have hgen : IsGeneratedOn (away affineChart f) (semistableBoundaryIdeal C) {algebraMap k K (toSemistable C).ϖ * ∏ j, (toSemistable C).x' j} :=
    ⟨Set.singleton_subset_iff.2 hz, fun _ _ => rfl⟩
  obtain ⟨s, hsA1, hsu, a0, hlog⟩ :=
    hGC K (semistableBoundaryIdeal C) (away affineChart f) C.R hA1 hR1 ⟨_, Set.finite_singleton _, hgen⟩ L
  set A2 := away (away affineChart f) s with hA2def
  obtain ⟨hA2, hspec2⟩ := hB.away_chart hA1 hsA1 hsu.2.1
  have hR2 : C.R ∈ spec A2 := by rw [hspec2]; exact ⟨hR1, hsu⟩
  have hA2R : A2 ≤ C.R := ((hB.spec_iff.1 hR2).2).1
  obtain ⟨hPA2, het⟩ := hlog.2.2.1
  obtain ⟨p, hp, hpU, -, -⟩ := hB.atPrime hA2R hR2
  obtain ⟨g, hgp, θ, F, G1, p1, n, hFm, hF, hder, hG0, hθ, hGinv, hall⟩ :=
    exists_monic_presentation_of_isEtaleInclusion (LogCharts.monoidTermAlgebra (k := k) L.e L.monoid L.y L.W) A2 hPA2 het p
  have hgU : IsUnitIn C.R (g : K) := by
    by_contra hc'; exact hgp ((hpU g).2 hc')
  obtain ⟨hA, hspecA⟩ := hB.away_chart hA2 g.2 hgU.2.1
  have hRA : C.R ∈ spec (away A2 (g : K)) := by rw [hspecA]; exact ⟨hR2, hgU⟩
  have hAR : away A2 (g : K) ≤ C.R := ((hB.spec_iff.1 hRA).2).1
  have hPt := monoidTermAlgebra_le_adjoin C L hQ hr hc hd he hy hW
  have hP2 : LogCharts.monoidTermAlgebra (k := k) L.e L.monoid L.y L.W ≤ away A2 (g : K) := hPA2.trans (le_away _ _)
  have hTA : ∀ z ∈ T, z ∈ away A2 (g : K) := fun z hz => le_away _ _ (le_away _ _ (hT hz))
  have htA : ∀ j, C.coord j ∈ away A2 (g : K) := fun j => hTA _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  set u := aeval θ G1 with hu
  have huA : u ∈ away A2 (g : K) := aeval_mem_of_le hP2 hθ G1
  have hS : LogCharts.monoidTermAlgebra (k := k) L.e L.monoid L.y L.W ≤ Algebra.adjoin vk.integer (insert θ (insert C.complementaryCoord (Set.range C.coord))) :=
    hPt.trans (Algebra.adjoin_mono (Set.subset_insert _ _))
  have hθS : θ ∈ Algebra.adjoin vk.integer (insert θ (insert C.complementaryCoord (Set.range C.coord))) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  refine ⟨away A2 (g : K), u ^ (n + 1), hA.1, hRA, ?_, ?_, hTA _ (Set.mem_insert _ _)⟩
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

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesLocalization
