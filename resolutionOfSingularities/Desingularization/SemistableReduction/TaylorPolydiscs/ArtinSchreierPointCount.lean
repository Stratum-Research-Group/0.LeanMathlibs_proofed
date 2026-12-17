import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerMap
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

section
variable {α β : Type*}

lemma encard_le_mul_of_mapsTo_of_fiber (s : Set α) (t : Set β) (f : α → β) (hst : Set.MapsTo f s t) {A B : ℕ}
    (ht : t.encard ≤ A) (hfib : ∀ b ∈ t, (s ∩ f ⁻¹' {b}).encard ≤ B) : s.encard ≤ (A * B : ℕ) := by
  classical
  have htf : t.Finite := Set.finite_of_encard_le_coe ht
  have hs : s = ⋃ b ∈ t, s ∩ f ⁻¹' {b} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨f x, hst hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hs]
  refine (htf.encard_biUnion_le _).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ htf]
  refine (Finset.sum_le_sum fun b hb => hfib b ((Set.Finite.mem_toFinset htf).1 hb)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  refine mul_le_mul_left ?_ _
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]; exact ht

lemma encard_eq_mul_of_mapsTo_of_fiber (s : Set α) (t : Set β) (f : α → β) (hst : Set.MapsTo f s t) {A B : ℕ}
    (ht : t.encard = A) (hfib : ∀ b ∈ t, (s ∩ f ⁻¹' {b}).encard = B) : s.encard = (A * B : ℕ) := by
  classical
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  have hs : s = ⋃ b ∈ t, s ∩ f ⁻¹' {b} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨f x, hst hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hs, htf.encard_biUnion]
  · rw [finsum_mem_eq_finite_toFinset_sum _ htf,
      Finset.sum_congr rfl fun b hb => hfib b ((Set.Finite.mem_toFinset htf).1 hb),
      Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, ← Set.encard_coe_eq_coe_finsetCard,
      Set.Finite.coe_toFinset, ht]
  · intro b _ b' _ hbb'
    refine Set.disjoint_left.2 fun x hx hx' => hbb' ?_
    exact hx.2.symm.trans hx'.2

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def mapPoint (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)

lemma inD_mapPoint {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint τ a) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτ h0) h0 h1.le hr m).trans_lt h1

lemma evalAt_comp_eq_evalAt_mapPoint {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τ a) f := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hτ h0) h0 h1 hr hf

lemma mapPoint_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    mapPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) a = mapPoint u (mapPoint w a) := by
  funext m; exact evalAt_comp_eq_evalAt_mapPoint hw ha (IsIntegral.isBounded (hu m).1)

lemma mapPoint_X (a : Fin j → P) : mapPoint (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a = a := by
  funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X a m

lemma mapPoint_mapPoint_of_leftInverse {v u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 v) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (u m) = X m)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : mapPoint u (mapPoint v a) = a := by
  rw [← mapPoint_comp hv hu ha, funext h, mapPoint_X]

lemma mapPoint_artinSchreierSubst {p : ℕ} (a : Fin j) (π : P) {b : Fin j → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    mapPoint (artinSchreierSubst p a π) b = fun m => if m = a then b a ^ p - π ^ (p - 1) * b a else b m := by
  funext m
  by_cases h : m = a
  · subst h
    simp only [mapPoint, artinSchreierSubst_self, if_true]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · simp only [mapPoint, artinSchreierSubst_of_ne p π h, if_neg h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]

variable (p) in
noncomputable def artinSchreierPoly (c y : P) : Polynomial P :=
  Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C y

lemma natDegree_artinSchreierPoly (c y : P) : (artinSchreierPoly p c y).natDegree = p := by
  have h2 := hp.out.two_le
  have h1 : (Polynomial.C c * Polynomial.X + Polynomial.C y : Polynomial P).natDegree < p := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
    refine max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_) ?_
    · rw [Polynomial.natDegree_X]; omega
    · rw [Polynomial.natDegree_C]; omega
  have e : artinSchreierPoly p c y = Polynomial.X ^ p - (Polynomial.C c * Polynomial.X + Polynomial.C y) := by
    unfold artinSchreierPoly; ring
  rw [e, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_X_pow]),
    Polynomial.natDegree_X_pow]

lemma artinSchreierPoly_ne_zero (c y : P) : artinSchreierPoly p c y ≠ 0 := by
  intro h; have := natDegree_artinSchreierPoly (p := p) c y; rw [h, Polynomial.natDegree_zero] at this
  exact hp.out.ne_zero this.symm

lemma mem_roots_artinSchreierPoly {c y x : P} : x ∈ (artinSchreierPoly p c y).roots ↔ x ^ p - c * x = y := by
  rw [Polynomial.mem_roots (artinSchreierPoly_ne_zero c y), Polynomial.IsRoot.def]
  simp [artinSchreierPoly, sub_eq_zero]

lemma encard_artinSchreier_solutions_le (c y : P) : {x : P | x ^ p - c * x = y}.encard ≤ p := by
  classical
  have : {x : P | x ^ p - c * x = y} = ((artinSchreierPoly p c y).roots.toFinset : Set P) := by
    ext x; rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots_artinSchreierPoly]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_artinSchreierPoly (p := p) c y).le)

lemma encard_artinSchreier_solutions_eq [IsAlgClosed P] [CharP P p] {c : P} (hc : c ≠ 0) (y : P) :
    {x : P | x ^ p - c * x = y}.encard = p := by
  classical
  have hset : {x : P | x ^ p - c * x = y} = ((artinSchreierPoly p c y).roots.toFinset : Set P) := by
    ext x; rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots_artinSchreierPoly]
  have hder : Polynomial.derivative (artinSchreierPoly p c y) = -Polynomial.C c := by
    simp [artinSchreierPoly, Polynomial.derivative_X_pow, CharP.cast_eq_zero]
  have hsep : (artinSchreierPoly p c y).Separable := by
    rw [Polynomial.separable_def, hder]
    refine ⟨0, -Polynomial.C c⁻¹, ?_⟩
    rw [zero_mul, zero_add, neg_mul_neg, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  rw [hset, Set.encard_coe_eq_coe_finsetCard,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_artinSchreierPoly]

lemma norm_lt_one_of_artinSchreier_eq {c y x : P} (hc : ‖c‖ < 1) (hy : ‖y‖ < 1) (hx : x ^ p - c * x = y) :
    ‖x‖ < 1 := by
  by_contra h
  push Not at h
  have h1 : ‖x‖ ≤ ‖x ^ p‖ := by
    rw [norm_pow]; exact le_self_pow₀ h hp.out.ne_zero
  have h2 : ‖c * x‖ < ‖x ^ p‖ := by
    rw [norm_mul]
    calc ‖c‖ * ‖x‖ < 1 * ‖x‖ := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le zero_lt_one h)
      _ ≤ ‖x ^ p‖ := by rw [one_mul]; exact h1
  have h3 : ‖x ^ p‖ ≤ max ‖x ^ p - c * x‖ ‖c * x‖ := by
    have := IsUltrametricDist.norm_add_le_max (x ^ p - c * x) (c * x)
    rwa [sub_add_cancel] at this
  rw [hx] at h3
  have : ‖x ^ p‖ ≤ ‖y‖ := by
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.2 h2)
  linarith [h1, h, this, hy]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower
