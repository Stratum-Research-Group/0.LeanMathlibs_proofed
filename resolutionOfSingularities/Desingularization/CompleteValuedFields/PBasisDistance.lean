import Desingularization.CompleteValuedFields.ScaledDifference
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GaussField p j P} {β : Fin j → G.O} {m₀ r : ℕ}
  {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {s : ℝ}

lemma isAdmissiblePair_refl {H : Type u} [NormedField H] (hM : M.det ≠ 0) (hs : 0 < s) (S : G.E →+* H)
    (hS : ∀ x, ‖S x‖ = ‖x‖) : IsAdmissiblePair G β M b s S S := by
  have hd : (M.map S).det ≠ 0 := by
    rw [show (M.map S).det = S M.det from (RingHom.map_det S M).symm]; exact (map_ne_zero S).mpr hM
  have nb : HasPowerBoundedTransition G M s S S := fun a c => by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · simp; positivity
  exact ⟨⟨fun x => ⟨hS x, hS x⟩, fun _ => rfl, fun _ => rfl⟩, ⟨0, le_rfl, zero_lt_one,
    fun x => by simp⟩, fun _ => rfl, nb, nb⟩

noncomputable def pBasisDist [Nonempty (Fin j)] {H : Type u} [NormedField H] (A B : G.E →+* H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m => ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖

lemma norm_sub_le_pBasisDist [Nonempty (Fin j)] {H : Type u} [NormedField H] (A B : G.E →+* H) (m : Fin j) :
    ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖ ≤ pBasisDist A B :=
  Finset.le_sup' (fun m => ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖) (Finset.mem_univ m)

lemma pBasisDist_comm [Nonempty (Fin j)] {H : Type u} [NormedField H] (A B : G.E →+* H) : pBasisDist A B = pBasisDist B A := by
  simp only [pBasisDist]; congr 1; funext m; rw [norm_sub_rev]

lemma pBasisDist_lt [Nonempty (Fin j)] {H : Type u} [NormedField H] {A B : G.E →+* H} {c : ℝ}
    (h : ∀ m, ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖ < c) : pBasisDist A B < c :=
  (Finset.sup'_lt_iff _).mpr fun m _ => h m

lemma eq_of_pBasisDist_nonpos [Nonempty (Fin j)] {H : Type u} [NormedField H] [IsUltrametricDist H]
    {A B : G.E →+* H} (hB : ∀ x, ‖B x‖ = ‖x‖) (hr : IsAdmissiblePair G β M b s A B) (h0 : pBasisDist A B ≤ 0) : A = B := by
  have := charP_field G
  obtain ⟨d, hd0, hd1, hd⟩ := hr.2.1
  refine (eq_of_norm_sub_le_of_eq_on_basis G.opb B A (fun x => (hB x).le) hd0 hd1 hd
    (fun m => ?_)).symm
  have := (norm_sub_le_pBasisDist A B m).trans h0
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp this))

lemma exists_norm_eq_embedding_algebraMap (hon : ∀ r : ℝ, 0 ≤ r → ∃ c : P, ‖c‖ = r) {r : ℝ} (hr : 0 ≤ r) :
    ∃ π : G.E, ‖π‖ = r ∧ ∃ c : P, π = G.ψ (algebraMap P G.O c) := by
  obtain ⟨c, hc⟩ := hon r hr
  refine ⟨G.ψ (algebraMap P G.O c), ?_, c, rfl⟩
  rw [G.iso]
  have : ((algebraMap P G.O c : G.O) : MvPowerSeries (Fin j) P) = C c := by
    simp [MvPowerSeries.algebraMap_apply]
  rw [this, PolydiscSeriesComposition.supNorm_C, hc]

lemma eq_apply_coordinate_of_pBasisDist_minimal [Nonempty (Fin j)] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [IsAlgClosed Q]
    (hM : M.det ≠ 0) (hs : 0 < s) {T₁ : G.E →+* Q} {ρ₀ : ℝ} {Cr : Set (G.E →+* Q)}
    (hCr : ∀ T, T ∈ Cr ↔ IsAdmissiblePair G β M b s T₁ T ∧ ∀ m, ‖T (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))‖ ≤ ρ₀)
    {A B : G.E →+* Q} (hA : A ∈ Cr) (hB : B ∈ Cr)
    (hmin : ∀ A' B', A' ∈ Cr → B' ∈ Cr → A' ≠ B' → pBasisDist A B ≤ pBasisDist A' B') (hρ : pBasisDist A B ≤ ρ₀)
    {π : G.E} (hπ : ‖π‖ = pBasisDist A B) (hTL : ∀ x, B x ∈ subfieldAdjoin A (scaledDifference A B π))
    (σ : subfieldAdjoin A (scaledDifference A B π) →+* Q) (hσ : ∀ y, ‖σ y‖ = ‖(y : Q)‖)
    (hσA : ∀ x, σ ⟨A x, apply_mem_subfieldAdjoin A B π x⟩ = A x)
    (hbd : ∀ m, ‖σ ⟨B (G.ψ (G.u m)), hTL _⟩ - B (G.ψ (G.u m))‖ < ‖π‖) :
    ∀ m, σ ⟨B (G.ψ (G.u m)), hTL _⟩ = B (G.ψ (G.u m)) := by
  let L := subfieldAdjoin A (scaledDifference A B π)
  let AL : G.E →+* L := A.codRestrict L (apply_mem_subfieldAdjoin A B π)
  let BL : G.E →+* L := B.codRestrict L hTL
  have hAr := ((hCr A).mp hA).1
  have hBr := ((hCr B).mp hB).1
  have hAB : IsAdmissiblePair G β M b s A B := isAdmissiblePair_trans hM hs (isAdmissiblePair_symm hAr) hBr
  have e1 : L.subtype.comp AL = A := RingHom.ext fun _ => rfl
  have e2 : L.subtype.comp BL = B := RingHom.ext fun _ => rfl
  have hL : IsAdmissiblePair G β M b s AL BL := isAdmissiblePair_of_comp_isometry L.subtype (fun y => rfl) hM (by rw [e1, e2]; exact hAB)
  have e3 : σ.comp AL = A := RingHom.ext fun x => hσA x
  have h2 : IsAdmissiblePair G β M b s A (σ.comp BL) := by
    have := isAdmissiblePair_comp_isometry σ hσ hM hL; rwa [e3] at this
  have hT'' : σ.comp BL ∈ Cr := by
    refine (hCr _).mpr ⟨isAdmissiblePair_trans hM hs hAr h2, fun m => ?_⟩
    have e : σ.comp BL (G.ψ (G.u m)) - T₁ (G.ψ (G.u m)) =
        (σ.comp BL (G.ψ (G.u m)) - A (G.ψ (G.u m))) + (A (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (((hCr A).mp hA).2 m))
    have e4 : σ.comp BL (G.ψ (G.u m)) - A (G.ψ (G.u m)) = σ (BL (G.ψ (G.u m)) - AL (G.ψ (G.u m))) := by
      rw [map_sub, RingHom.comp_apply]
      congr 1
      exact (hσA _).symm
    rw [e4, hσ]
    exact (norm_sub_le_pBasisDist A B m).trans hρ
  by_contra hcon
  push Not at hcon
  have hne : σ.comp BL ≠ B := by
    intro h; apply hcon.elim; intro m hm; apply hm
    have := congrArg (fun T : G.E →+* Q => T (G.ψ (G.u m))) h
    exact this
  have h3 := hmin B (σ.comp BL) hB hT'' hne.symm
  have h4 : pBasisDist B (σ.comp BL) < ‖π‖ := pBasisDist_lt fun m => hbd m
  linarith

lemma norm_subfield_coe {Q : Type u} [NormedField Q] (L : Subfield Q) (x : L) : ‖x‖ = ‖(x : Q)‖ := rfl

lemma isOrthonormalPBasis_congr_subfield {Q : Type u} [NormedField Q] {L1 L2 : Subfield Q} (h : L1 = L2) {u : Fin j → Q}
    (hu1 : ∀ m, u m ∈ L1) (hu2 : ∀ m, u m ∈ L2)
    (h1 : IsOrthonormalPBasis p fun m => (⟨u m, hu1 m⟩ : L1)) : IsOrthonormalPBasis p fun m => (⟨u m, hu2 m⟩ : L2) := by
  subst h; exact h1

lemma isAdmissiblePair_of_comp_isometry_eq {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H} {S' T' : G.E →+* H'}
    (h : IsAdmissiblePair G β M b s S' T') (e1 : σ.comp S = S') (e2 : σ.comp T = T') : IsAdmissiblePair G β M b s S T := by
  subst e1 e2; exact isAdmissiblePair_of_comp_isometry σ hσ hM h

lemma eq_of_isAdmissiblePair_of_isOrthonormalPBasis {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]
    (hM : M.det ≠ 0)
    (hAdmissiblePairBound : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, IsAdmissiblePair G β M b s A B →
      IsOrthonormalPBasis p (fun m => A (G.ψ (G.u m))) → IsOrthonormalPBasis p (fun m => B (G.ψ (G.u m))) → A = B)
    {A B : G.E →+* Q} (hArel : IsAdmissiblePair G β M b s A B) {π : G.E}
    (hBL : ∀ x, B x ∈ subfieldAdjoin A (scaledDifference A B π)) (hAL : ∀ x, A x ∈ subfieldAdjoin B (scaledDifference B A π))
    (hcl : IsClosed (subfieldAdjoin A (scaledDifference A B π) : Set Q))
    (opbA : IsOrthonormalPBasis p fun m => (⟨A (G.ψ (G.u m)), apply_mem_subfieldAdjoin A B π _⟩ : subfieldAdjoin A (scaledDifference A B π)))
    (opbB : IsOrthonormalPBasis p fun m => (⟨B (G.ψ (G.u m)), apply_mem_subfieldAdjoin B A π _⟩ : subfieldAdjoin B (scaledDifference B A π))) :
    A = B := by
  have hL : subfieldAdjoin B (scaledDifference B A π) = subfieldAdjoin A (scaledDifference A B π) := by
    apply le_antisymm
    · refine Subfield.closure_le.mpr ?_
      rintro _ (⟨x, rfl⟩ | ⟨m, rfl⟩)
      · exact hBL x
      · exact Subfield.div_mem _ (Subfield.sub_mem _ (apply_mem_subfieldAdjoin A B π _) (hBL _)) (hBL _)
    · refine Subfield.closure_le.mpr ?_
      rintro _ (⟨x, rfl⟩ | ⟨m, rfl⟩)
      · exact hAL x
      · exact Subfield.div_mem _ (Subfield.sub_mem _ (apply_mem_subfieldAdjoin B A π _) (hAL _)) (hAL _)
  have opbB' := isOrthonormalPBasis_congr_subfield hL (fun m => apply_mem_subfieldAdjoin B A π _) (fun m => hBL _) opbB
  have h := hAdmissiblePairBound _ hcl (A.codRestrict _ (apply_mem_subfieldAdjoin A B π)) (B.codRestrict _ hBL)
    (isAdmissiblePair_of_comp_isometry_eq (subfieldAdjoin A (scaledDifference A B π)).subtype (fun y => rfl) hM hArel rfl rfl) opbA opbB'
  exact RingHom.ext fun x => congrArg Subtype.val (RingHom.congr_fun h x)

lemma eq_of_isAdmissiblePair_of_isAlgClosed [Nonempty (Fin j)] (hOrthoPBasisPreserved : OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFiniteSeparableCommonZeros : FiniteSeparableCommonZeros.{u})
    (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ c : P, ‖c‖ = r)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]
    (hM : M.det ≠ 0) (hs : 0 < s)
    (hAdmissiblePairBound : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, IsAdmissiblePair G β M b s A B →
      IsOrthonormalPBasis p (fun m => A (G.ψ (G.u m))) → IsOrthonormalPBasis p (fun m => B (G.ψ (G.u m))) → A = B)
    {T₁ T₂ : G.E →+* Q} (h12 : IsAdmissiblePair G β M b s T₁ T₂) (hne : T₁ ≠ T₂) : False := by
  have hT₁ : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (h12.1.1 x).1
  set ρ₀ := pBasisDist T₁ T₂ with hρ₀
  have hρ₀pos : 0 < ρ₀ := by
    by_contra h; push Not at h; exact hne (eq_of_pBasisDist_nonpos (fun x => (h12.1.1 x).2) h12 h)
  have hρ₀1 : ρ₀ < 1 := by
    obtain ⟨d, hd0, hd1, hd⟩ := h12.2.1
    refine pBasisDist_lt fun m => (hd _).trans_lt ?_
    have := (G.opb.2 (fun _ => 0) (fun _ => 0)).2 m
    calc d * ‖G.ψ (G.u m)‖ ≤ d * 1 := mul_le_mul_of_nonneg_left this hd0
      _ < 1 := by linarith
  obtain ⟨π₀, hπ₀, -⟩ := exists_norm_eq_embedding_algebraMap (G := G) hon hρ₀pos.le
  let Cr : Set (G.E →+* Q) :=
    {T | IsAdmissiblePair G β M b s T₁ T ∧ ∀ m, ‖T (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))‖ ≤ ρ₀}
  have hCr : ∀ T, T ∈ Cr ↔ IsAdmissiblePair G β M b s T₁ T ∧ ∀ m, ‖T (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))‖ ≤ ρ₀ :=
    fun T => Iff.rfl
  have hCrf : Cr.Finite := by
    refine (finite_setOf_close_isometric_homs β hT₁ hFiniteSeparableCommonZeros hj π₀ (by rw [hπ₀]; exact hρ₀pos) (by rw [hπ₀]; exact hρ₀1)).subset ?_
    rintro T ⟨hr, hb⟩
    exact ⟨fun x => (hr.1.1 x).2, hr.2.1, fun i => (hr.1.2.2 i).symm, fun m => by rw [hπ₀]; exact hb m⟩
  let Pr : Set ((G.E →+* Q) × (G.E →+* Q)) := {q | q.1 ∈ Cr ∧ q.2 ∈ Cr ∧ q.1 ≠ q.2}
  have hPrf : Pr.Finite := (hCrf.prod hCrf).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have h1C : T₁ ∈ Cr := ⟨isAdmissiblePair_refl hM hs T₁ hT₁, fun m => by simp [hρ₀pos.le]⟩
  have h2C : T₂ ∈ Cr := ⟨h12, fun m => norm_sub_le_pBasisDist T₁ T₂ m⟩
  have hPrn : Pr.Nonempty := ⟨(T₁, T₂), h1C, h2C, hne⟩
  obtain ⟨q, hq, hqmin⟩ := hPrf.toFinset.exists_min_image (fun q => pBasisDist q.1 q.2)
    (hPrf.toFinset_nonempty.mpr hPrn)
  obtain ⟨A, B⟩ := q
  obtain ⟨hA, hB, hAB⟩ := (Set.Finite.mem_toFinset hPrf).mp hq
  have hmin : ∀ A' B', A' ∈ Cr → B' ∈ Cr → A' ≠ B' → pBasisDist A B ≤ pBasisDist A' B' := by
    intro A' B' hA' hB' hne'
    exact hqmin (A', B') ((Set.Finite.mem_toFinset hPrf).mpr ⟨hA', hB', hne'⟩)
  have hArel : IsAdmissiblePair G β M b s A B := isAdmissiblePair_trans hM hs (isAdmissiblePair_symm hA.1) hB.1
  have hA' : ∀ x, ‖A x‖ = ‖x‖ := fun x => (hArel.1.1 x).1
  have hB' : ∀ x, ‖B x‖ = ‖x‖ := fun x => (hArel.1.1 x).2
  have hρpos : 0 < pBasisDist A B := by
    by_contra h; push Not at h; exact hAB (eq_of_pBasisDist_nonpos hB' hArel h)
  have hρ : pBasisDist A B ≤ ρ₀ := hmin T₁ T₂ h1C h2C hne
  obtain ⟨π, hπ, -⟩ := exists_norm_eq_embedding_algebraMap (G := G) hon hρpos.le
  obtain ⟨d, hd0, hd1, hd⟩ := hArel.2.1
  have hβAB : ∀ i, B (G.ψ (β i)) = A (G.ψ (β i)) := fun i => (hArel.1.2.2 i).symm
  obtain ⟨hBL, hcl, opbA⟩ := isClosed_and_isOrthonormalPBasis_subfieldAdjoin β hOrthoPBasisPreserved hFiniteSeparableCommonZeros hj hA' hB' hd0 hd1 hd hβAB π (by rw [hπ]; exact hρpos)
    (by rw [hπ]; linarith) (fun m => by rw [hπ]; exact norm_sub_le_pBasisDist A B m)
    (fun hTL σ hσ hσA hbd => eq_apply_coordinate_of_pBasisDist_minimal hM hs hCr hA hB hmin hρ hπ hTL σ hσ hσA hbd)
  have hminB : ∀ A' B', A' ∈ Cr → B' ∈ Cr → A' ≠ B' → pBasisDist B A ≤ pBasisDist A' B' := fun A' B' h1 h2 h3 => by
    rw [pBasisDist_comm]; exact hmin A' B' h1 h2 h3
  have hπ' : ‖π‖ = pBasisDist B A := by rw [hπ, pBasisDist_comm]
  obtain ⟨hAL, -, opbB⟩ := isClosed_and_isOrthonormalPBasis_subfieldAdjoin β hOrthoPBasisPreserved hFiniteSeparableCommonZeros hj hB' hA' hd0 hd1
    (fun x => by rw [norm_sub_rev]; exact hd x) (fun i => (hβAB i).symm) π (by rw [hπ]; exact hρpos)
    (by rw [hπ]; linarith) (fun m => by rw [hπ']; exact norm_sub_le_pBasisDist B A m)
    (fun hTL σ hσ hσA hbd => eq_apply_coordinate_of_pBasisDist_minimal hM hs hCr hB hA hminB (by rw [pBasisDist_comm]; exact hρ) hπ' hTL σ
      hσ hσA hbd)
  exact hAB (eq_of_isAdmissiblePair_of_isOrthonormalPBasis hM hAdmissiblePairBound hArel hBL hAL hcl opbA opbB)

end

lemma existsUnique_pBasis_expansion {K : Type u} [NormedField K] {p j : ℕ} [Fact p.Prime] [CharP K p] {u : Fin j → K}
    (hu : IsOrthonormalPBasis p u) (N : ℕ) (x : K) : ∃! z : (Fin j → Fin (p ^ N)) → K,
      x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * z I ^ p ^ N ∧ ∀ I, ‖z I‖ ^ p ^ N ≤ Real.exp 0 * ‖x‖ := by
  obtain ⟨b, hb, hbn⟩ := exists_eq_sum_monomialEval_mul_pow_pow hu N x
  refine ⟨b, ⟨hb, fun I => by rw [Real.exp_zero, one_mul]; exact hbn I⟩, fun z hz => ?_⟩
  have h1 : x = ∑ I, monomialEval u I * z I ^ p ^ N := hz.1
  exact eq_of_sum_monomialEval_mul_pow_pow_eq hu N z b (h1.symm.trans hb)

lemma completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
