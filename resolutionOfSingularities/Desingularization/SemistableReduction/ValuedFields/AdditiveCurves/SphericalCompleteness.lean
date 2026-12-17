import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuationAtZero
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GlobalFrame p j P} {β : Fin j → G.O} {m₀ r : ℕ}
  {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {s : ℝ}

lemma relation_refl {H : Type u} [NormedField H] (hM : M.det ≠ 0) (hs : 0 < s) (S : G.E →+* H)
    (hS : ∀ x, ‖S x‖ = ‖x‖) : Relation G β M b s S S := by
  have hd : (M.map S).det ≠ 0 := by
    rw [show (M.map S).det = S M.det from (RingHom.map_det S M).symm]; exact (map_ne_zero S).mpr hM
  have nb : NormalBasis G M s S S := fun a c => by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · simp; positivity
  exact ⟨⟨fun x => ⟨hS x, hS x⟩, fun _ => rfl, fun _ => rfl⟩, ⟨0, le_rfl, zero_lt_one,
    fun x => by simp⟩, fun _ => rfl, nb, nb⟩

noncomputable def finiteDifference [Nonempty (Fin j)] {H : Type u} [NormedField H] (A B : G.E →+* H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m => ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖

lemma le_distance [Nonempty (Fin j)] {H : Type u} [NormedField H] (A B : G.E →+* H) (m : Fin j) :
    ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖ ≤ finiteDifference A B :=
  Finset.le_sup' (fun m => ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖) (Finset.mem_univ m)

lemma distance_symm [Nonempty (Fin j)] {H : Type u} [NormedField H] (A B : G.E →+* H) : finiteDifference A B = finiteDifference B A := by
  simp only [finiteDifference]; congr 1; funext m; rw [norm_sub_rev]

lemma distance_lt [Nonempty (Fin j)] {H : Type u} [NormedField H] {A B : G.E →+* H} {c : ℝ}
    (h : ∀ m, ‖B (G.ψ (G.u m)) - A (G.ψ (G.u m))‖ < c) : finiteDifference A B < c :=
  (Finset.sup'_lt_iff _).mpr fun m _ => h m

lemma eq_of_distance [Nonempty (Fin j)] {H : Type u} [NormedField H] [IsUltrametricDist H]
    {A B : G.E →+* H} (hB : ∀ x, ‖B x‖ = ‖x‖) (hr : Relation G β M b s A B) (h0 : finiteDifference A B ≤ 0) : A = B := by
  have := charP_residueField G
  obtain ⟨d, hd0, hd1, hd⟩ := hr.2.1
  refine (unique G.opb B A (fun x => (hB x).le) hd0 hd1 hd
    (fun m => ?_)).symm
  have := (le_distance A B m).trans h0
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp this))

lemma exists_uniformizer (hon : ∀ r : ℝ, 0 ≤ r → ∃ c : P, ‖c‖ = r) {r : ℝ} (hr : 0 ≤ r) :
    ∃ π : G.E, ‖π‖ = r ∧ ∃ c : P, π = G.ψ (algebraMap P G.O c) := by
  obtain ⟨c, hc⟩ := hon r hr
  refine ⟨G.ψ (algebraMap P G.O c), ?_, c, rfl⟩
  rw [G.iso]
  have : ((algebraMap P G.O c : G.O) : MvPowerSeries (Fin j) P) = C c := by
    simp [MvPowerSeries.algebraMap_apply]
  rw [this, SeriesComposition.supNorm_C, hc]

lemma isMinimal_of_minimal [Nonempty (Fin j)] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [IsAlgClosed Q]
    (hM : M.det ≠ 0) (hs : 0 < s) {T₁ : G.E →+* Q} {ρ₀ : ℝ} {Cr : Set (G.E →+* Q)}
    (hCr : ∀ T, T ∈ Cr ↔ Relation G β M b s T₁ T ∧ ∀ m, ‖T (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))‖ ≤ ρ₀)
    {A B : G.E →+* Q} (hA : A ∈ Cr) (hB : B ∈ Cr)
    (hmin : ∀ A' B', A' ∈ Cr → B' ∈ Cr → A' ≠ B' → finiteDifference A B ≤ finiteDifference A' B') (hρ : finiteDifference A B ≤ ρ₀)
    {π : G.E} (hπ : ‖π‖ = finiteDifference A B) (hTL : ∀ x, B x ∈ adjoin A (valuationAtZero A B π))
    (σ : adjoin A (valuationAtZero A B π) →+* Q) (hσ : ∀ y, ‖σ y‖ = ‖(y : Q)‖)
    (hσA : ∀ x, σ ⟨A x, mem_adjoin_set A B π x⟩ = A x)
    (hbd : ∀ m, ‖σ ⟨B (G.ψ (G.u m)), hTL _⟩ - B (G.ψ (G.u m))‖ < ‖π‖) :
    ∀ m, σ ⟨B (G.ψ (G.u m)), hTL _⟩ = B (G.ψ (G.u m)) := by
  let L := adjoin A (valuationAtZero A B π)
  let AL : G.E →+* L := A.codRestrict L (mem_adjoin_set A B π)
  let BL : G.E →+* L := B.codRestrict L hTL
  have hAr := ((hCr A).mp hA).1
  have hBr := ((hCr B).mp hB).1
  have hAB : Relation G β M b s A B := relation_trans hM hs (relation_symm hAr) hBr
  have e1 : L.subtype.comp AL = A := RingHom.ext fun _ => rfl
  have e2 : L.subtype.comp BL = B := RingHom.ext fun _ => rfl
  have hL : Relation G β M b s AL BL := relation_comap L.subtype (fun y => rfl) hM (by rw [e1, e2]; exact hAB)
  have e3 : σ.comp AL = A := RingHom.ext fun x => hσA x
  have h2 : Relation G β M b s A (σ.comp BL) := by
    have := relation_map σ hσ hM hL; rwa [e3] at this
  have hT'' : σ.comp BL ∈ Cr := by
    refine (hCr _).mpr ⟨relation_trans hM hs hAr h2, fun m => ?_⟩
    have e : σ.comp BL (G.ψ (G.u m)) - T₁ (G.ψ (G.u m)) =
        (σ.comp BL (G.ψ (G.u m)) - A (G.ψ (G.u m))) + (A (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (((hCr A).mp hA).2 m))
    have e4 : σ.comp BL (G.ψ (G.u m)) - A (G.ψ (G.u m)) = σ (BL (G.ψ (G.u m)) - AL (G.ψ (G.u m))) := by
      rw [map_sub, RingHom.comp_apply]
      congr 1
      exact (hσA _).symm
    rw [e4, hσ]
    exact (le_distance A B m).trans hρ
  by_contra hcon
  push Not at hcon
  have hne : σ.comp BL ≠ B := by
    intro h; apply hcon.elim; intro m hm; apply hm
    have := congrArg (fun T : G.E →+* Q => T (G.ψ (G.u m))) h
    exact this
  obtain ⟨m0, hm0⟩ := hcon
  have h3 := hmin B (σ.comp BL) hB hT'' hne.symm
  have h4 : finiteDifference B (σ.comp BL) < ‖π‖ := distance_lt fun m => hbd m
  linarith

lemma norm_restrict_subfield {Q : Type u} [NormedField Q] (L : Subfield Q) (x : L) : ‖x‖ = ‖(x : Q)‖ := rfl

lemma orthogonalBasis_congr {Q : Type u} [NormedField Q] {L1 L2 : Subfield Q} (h : L1 = L2) {u : Fin j → Q}
    (hu1 : ∀ m, u m ∈ L1) (hu2 : ∀ m, u m ∈ L2)
    (h1 : IsOrthogonalBasis p fun m => (⟨u m, hu1 m⟩ : L1)) : IsOrthogonalBasis p fun m => (⟨u m, hu2 m⟩ : L2) := by
  subst h; exact h1

lemma relation_comap_iff {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H} {S' T' : G.E →+* H'}
    (h : Relation G β M b s S' T') (e1 : σ.comp S = S') (e2 : σ.comp T = T') : Relation G β M b s S T := by
  subst e1 e2; exact relation_comap σ hσ hM h

lemma exists_close_pair {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]
    (hM : M.det ≠ 0)
    (hRelationClosedSubfield : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, Relation G β M b s A B →
      IsOrthogonalBasis p (fun m => A (G.ψ (G.u m))) → IsOrthogonalBasis p (fun m => B (G.ψ (G.u m))) → A = B)
    {A B : G.E →+* Q} (hArel : Relation G β M b s A B) {π : G.E}
    (hBL : ∀ x, B x ∈ adjoin A (valuationAtZero A B π)) (hAL : ∀ x, A x ∈ adjoin B (valuationAtZero B A π))
    (hcl : IsClosed (adjoin A (valuationAtZero A B π) : Set Q))
    (opbA : IsOrthogonalBasis p fun m => (⟨A (G.ψ (G.u m)), mem_adjoin_set A B π _⟩ : adjoin A (valuationAtZero A B π)))
    (opbB : IsOrthogonalBasis p fun m => (⟨B (G.ψ (G.u m)), mem_adjoin_set B A π _⟩ : adjoin B (valuationAtZero B A π))) :
    A = B := by
  have hL : adjoin B (valuationAtZero B A π) = adjoin A (valuationAtZero A B π) := by
    apply le_antisymm
    · refine Subfield.closure_le.mpr ?_
      rintro _ (⟨x, rfl⟩ | ⟨m, rfl⟩)
      · exact hBL x
      · exact Subfield.div_mem _ (Subfield.sub_mem _ (mem_adjoin_set A B π _) (hBL _)) (hBL _)
    · refine Subfield.closure_le.mpr ?_
      rintro _ (⟨x, rfl⟩ | ⟨m, rfl⟩)
      · exact hAL x
      · exact Subfield.div_mem _ (Subfield.sub_mem _ (mem_adjoin_set B A π _) (hAL _)) (hAL _)
  have opbB' := orthogonalBasis_congr hL (fun m => mem_adjoin_set B A π _) (fun m => hBL _) opbB
  have h := hRelationClosedSubfield _ hcl (A.codRestrict _ (mem_adjoin_set A B π)) (B.codRestrict _ hBL)
    (relation_comap_iff (adjoin A (valuationAtZero A B π)).subtype (fun y => rfl) hM hArel rfl rfl) opbA opbB'
  exact RingHom.ext fun x => congrArg Subtype.val (RingHom.congr_fun h x)

lemma decomposition_quotient [Nonempty (Fin j)] (hFB : firstBreak.{u} p) (hFZ : FiniteZeros.{u})
    (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ c : P, ‖c‖ = r)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]
    (hM : M.det ≠ 0) (hs : 0 < s)
    (hRelationClosedSubfield : ∀ L : Subfield Q, IsClosed (L : Set Q) → ∀ A B : G.E →+* L, Relation G β M b s A B →
      IsOrthogonalBasis p (fun m => A (G.ψ (G.u m))) → IsOrthogonalBasis p (fun m => B (G.ψ (G.u m))) → A = B)
    {T₁ T₂ : G.E →+* Q} (h12 : Relation G β M b s T₁ T₂) (hne : T₁ ≠ T₂) : False := by
  have hT₁ : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (h12.1.1 x).1
  set ρ₀ := finiteDifference T₁ T₂ with hρ₀
  have hρ₀pos : 0 < ρ₀ := by
    by_contra h; push Not at h; exact hne (eq_of_distance (fun x => (h12.1.1 x).2) h12 h)
  have hρ₀1 : ρ₀ < 1 := by
    obtain ⟨d, hd0, hd1, hd⟩ := h12.2.1
    refine distance_lt fun m => (hd _).trans_lt ?_
    have := (G.opb.2 (fun _ => 0) (fun _ => 0)).2 m
    calc d * ‖G.ψ (G.u m)‖ ≤ d * 1 := mul_le_mul_of_nonneg_left this hd0
      _ < 1 := by linarith
  obtain ⟨π₀, hπ₀, -⟩ := exists_uniformizer (G := G) hon hρ₀pos.le
  let Cr : Set (G.E →+* Q) :=
    {T | Relation G β M b s T₁ T ∧ ∀ m, ‖T (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))‖ ≤ ρ₀}
  have hCr : ∀ T, T ∈ Cr ↔ Relation G β M b s T₁ T ∧ ∀ m, ‖T (G.ψ (G.u m)) - T₁ (G.ψ (G.u m))‖ ≤ ρ₀ :=
    fun T => Iff.rfl
  have hCrf : Cr.Finite := by
    refine (points_finite β hT₁ hFZ hj π₀ (by rw [hπ₀]; exact hρ₀pos) (by rw [hπ₀]; exact hρ₀1)).subset ?_
    rintro T ⟨hr, hb⟩
    exact ⟨fun x => (hr.1.1 x).2, hr.2.1, fun i => (hr.1.2.2 i).symm, fun m => by rw [hπ₀]; exact hb m⟩
  let Pr : Set ((G.E →+* Q) × (G.E →+* Q)) := {q | q.1 ∈ Cr ∧ q.2 ∈ Cr ∧ q.1 ≠ q.2}
  have hPrf : Pr.Finite := (hCrf.prod hCrf).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have h1C : T₁ ∈ Cr := ⟨relation_refl hM hs T₁ hT₁, fun m => by simp [hρ₀pos.le]⟩
  have h2C : T₂ ∈ Cr := ⟨h12, fun m => le_distance T₁ T₂ m⟩
  have hPrn : Pr.Nonempty := ⟨(T₁, T₂), h1C, h2C, hne⟩
  obtain ⟨q, hq, hqmin⟩ := hPrf.toFinset.exists_min_image (fun q => finiteDifference q.1 q.2)
    (hPrf.toFinset_nonempty.mpr hPrn)
  obtain ⟨A, B⟩ := q
  obtain ⟨hA, hB, hAB⟩ := (Set.Finite.mem_toFinset hPrf).mp hq
  have hmin : ∀ A' B', A' ∈ Cr → B' ∈ Cr → A' ≠ B' → finiteDifference A B ≤ finiteDifference A' B' := by
    intro A' B' hA' hB' hne'
    exact hqmin (A', B') ((Set.Finite.mem_toFinset hPrf).mpr ⟨hA', hB', hne'⟩)
  have hArel : Relation G β M b s A B := relation_trans hM hs (relation_symm hA.1) hB.1
  have hA' : ∀ x, ‖A x‖ = ‖x‖ := fun x => (hArel.1.1 x).1
  have hB' : ∀ x, ‖B x‖ = ‖x‖ := fun x => (hArel.1.1 x).2
  have hρpos : 0 < finiteDifference A B := by
    by_contra h; push Not at h; exact hAB (eq_of_distance hB' hArel h)
  have hρ : finiteDifference A B ≤ ρ₀ := hmin T₁ T₂ h1C h2C hne
  obtain ⟨π, hπ, -⟩ := exists_uniformizer (G := G) hon hρpos.le
  obtain ⟨d, hd0, hd1, hd⟩ := hArel.2.1
  have hβAB : ∀ i, B (G.ψ (β i)) = A (G.ψ (β i)) := fun i => (hArel.1.2.2 i).symm
  obtain ⟨hBL, hcl, opbA⟩ := exists_basis_extension β hFB hFZ hj hA' hB' hd0 hd1 hd hβAB π (by rw [hπ]; exact hρpos)
    (by rw [hπ]; linarith) (fun m => by rw [hπ]; exact le_distance A B m)
    (fun hTL σ hσ hσA hbd => isMinimal_of_minimal hM hs hCr hA hB hmin hρ hπ hTL σ hσ hσA hbd)
  have hminB : ∀ A' B', A' ∈ Cr → B' ∈ Cr → A' ≠ B' → finiteDifference B A ≤ finiteDifference A' B' := fun A' B' h1 h2 h3 => by
    rw [distance_symm]; exact hmin A' B' h1 h2 h3
  have hπ' : ‖π‖ = finiteDifference B A := by rw [hπ, distance_symm]
  obtain ⟨hAL, -, opbB⟩ := exists_basis_extension β hFB hFZ hj hB' hA' hd0 hd1
    (fun x => by rw [norm_sub_rev]; exact hd x) (fun i => (hβAB i).symm) π (by rw [hπ]; exact hρpos)
    (by rw [hπ]; linarith) (fun m => by rw [hπ']; exact le_distance B A m)
    (fun hTL σ hσ hσA hbd => isMinimal_of_minimal hM hs hCr hB hA hminB (by rw [distance_symm]; exact hρ) hπ' hTL σ
      hσ hσA hbd)
  exact hAB (exists_close_pair hM hRelationClosedSubfield hArel hBL hAL hcl opbA opbB)

end

lemma exponent_mem_interval {K : Type u} [NormedField K] {p j : ℕ} [Fact p.Prime] [CharP K p] {u : Fin j → K}
    (hu : IsOrthogonalBasis p u) (N : ℕ) (x : K) : ∃! z : (Fin j → Fin (p ^ N)) → K,
      x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * z I ^ p ^ N ∧ ∀ I, ‖z I‖ ^ p ^ N ≤ Real.exp 0 * ‖x‖ := by
  obtain ⟨b, hb, hbn⟩ := exists_expansion hu N x
  refine ⟨b, ⟨hb, fun I => by rw [Real.exp_zero, one_mul]; exact hbn I⟩, fun z hz => ?_⟩
  have h1 : x = ∑ I, monomial u I * z I ^ p ^ N := hz.1
  exact expansion_unique hu N z b (h1.symm.trans hb)

lemma complete_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) :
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

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
