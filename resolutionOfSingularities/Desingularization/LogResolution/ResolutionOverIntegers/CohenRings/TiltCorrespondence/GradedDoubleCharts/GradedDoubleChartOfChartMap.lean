import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.HomogeneousProjection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedAdicCompletion
universe u

variable {p : ℕ} [hp : Fact p.Prime]
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb] {j : ℕ}

theorem isHomogeneous_induction_on {k L : Type u} [CommRing k] [Field L] [Algebra k L] {G : TorusGrading k L j} {A : Subalgebra k L}
    (hA : G.IsHomogeneous A) (C : A → Prop) (h : ∀ (w : Fin j → ℤ) (a : A), (a : L) ∈ G.pc w → C a) (h0 : C 0)
    (hadd : ∀ a b, C a → C b → C (a + b)) (a : A) : C a := by
  have key : ∃ hy : (a : L) ∈ A, C ⟨a, hy⟩ := by
    refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule A)
      (motive := fun y => ∃ hy : y ∈ A, C ⟨y, hy⟩) (hA a.2) (fun w y hy => ⟨hy.2, h w _ hy.1⟩) ⟨zero_mem _, h0⟩ ?_
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    exact ⟨add_mem hx hy, hadd _ _ h1 h2⟩
  exact key.2

theorem pow_mem_piece_nsmul {k L : Type u} [CommRing k] [Field L] [Algebra k L] (G : TorusGrading k L j) {d : Fin j → ℤ} {x : L}
    (hx : x ∈ G.pc d) (n : ℕ) : x ^ n ∈ G.pc (n • d) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

variable (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (𝒢 : GradedChart (p := p) D.C j) (Gb : TorusGrading κ Kb j)

def homogeneousModPowSubgroup (M : ℕ) (w : Fin j → ℤ) : AddSubgroup D.Rb where
  carrier := {b | (b : Kb) ∈ Gb.pc w ∧ ∃ s ∈ 𝒢.𝒜 w, ∃ y, D.ιb b =
    Ideal.Quotient.mk _ s + Ideal.Quotient.mk (Ideal.span {(p : D.S)}) D.C.monomial ^ M * y}
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨h1, s, hs, y, e⟩ ⟨h2, s', hs', y', e'⟩
    exact ⟨add_mem h1 h2, s + s', add_mem hs hs', y + y', by rw [map_add, e, e', map_add]; ring⟩
  neg_mem' := by
    rintro a ⟨h1, s, hs, y, e⟩
    exact ⟨neg_mem h1, -s, neg_mem hs, -y, by rw [map_neg, e, map_neg]; ring⟩

theorem mem_homogeneousModPowSubgroup_of_mem_piece (hInv : Gb.IsHomogeneous D.Rb) (xb : Fin D.n → D.Rb) (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))
    (hw : ∀ l, ((xb l : D.Rb) : Kb) ∈ Gb.pc (𝒢.wt l)) {dπ : Fin j → ℤ} (hπ : ((D.πRb : D.Rb) : Kb) ∈ Gb.pc dπ)
    (h1 : ∀ (w : Fin j → ℤ) (b : D.Rb), (b : Kb) ∈ Gb.pc w → b ∈ homogeneousModPowSubgroup D 𝒢 Gb 1 w) (M : ℕ) (l : Fin j → ℤ) (r : D.Rb)
    (hr : (r : Kb) ∈ Gb.pc l) : r ∈ homogeneousModPowSubgroup D 𝒢 Gb M l := by
  let 𝒢₀ : GradedModPowers D.S D.C.completionIdeal j := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩
  have h0 : ((p : ℕ) : D.S ⧸ Ideal.span {(p : D.S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hmul : ∀ w w' a b, a ∈ homogeneousModPowSubgroup D 𝒢 Gb M w → b ∈ homogeneousModPowSubgroup D 𝒢 Gb M w' → a * b ∈ homogeneousModPowSubgroup D 𝒢 Gb M (w + w') := by
    rintro w w' a b ⟨h1, s, hs, y, e⟩ ⟨h2, s', hs', y', e'⟩
    exact ⟨Gb.mul _ _ _ _ h1 h2, s * s', GradingModPowers.mul_mem_homogeneous 𝒢₀ hs hs',
      y * Ideal.Quotient.mk _ s' + Ideal.Quotient.mk _ s * y' + Ideal.Quotient.mk _ D.C.monomial ^ M * y * y',
      by rw [map_mul, e, e', map_mul]; ring⟩
  let N : AddSubgroup D.Rb := ⨆ w, homogeneousModPowSubgroup D 𝒢 Gb M w
  have hN : ∀ w a, a ∈ homogeneousModPowSubgroup D 𝒢 Gb M w → a ∈ N := fun w a ha => AddSubgroup.mem_iSup_of_mem w ha
  have hNmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N := by
    intro a ha b hb
    refine AddSubgroup.iSup_induction (C := fun a => a * b ∈ N) _ ha (fun w a ha => ?_) (by simp) ?_
    · refine AddSubgroup.iSup_induction (C := fun b => a * b ∈ N) _ hb (fun w' b hb => hN _ _ (hmul _ _ _ _ ha hb))
        (by simp) fun x y hx hy => by rw [mul_add]; exact add_mem hx hy
    · intro x y hx hy; rw [add_mul]; exact add_mem hx hy
  have hN1 : (1 : D.Rb) ∈ N := hN 0 1 ⟨Gb.one, 1, GradingModPowers.one_mem_homogeneous_zero 𝒢₀, 0, by simp⟩
  have hq : M ≤ p ^ M := (Nat.lt_pow_self hp.out.one_lt).le
  have hpowS : ∀ (w : Fin j → ℤ) (s : D.S), s ∈ 𝒢.𝒜 w → ∀ n : ℕ, s ^ n ∈ 𝒢.𝒜 (n • w) := fun w s hs n => by
    induction n with
    | zero => simpa using GradingModPowers.one_mem_homogeneous_zero 𝒢₀
    | succ n ih => rw [pow_succ, succ_nsmul]; exact GradingModPowers.mul_mem_homogeneous 𝒢₀ ih hs
  have hpow : ∀ g : D.Rb, ∃ a ∈ N, D.ιb a = D.ιb g ^ p ^ M := by
    refine isHomogeneous_induction_on hInv _ (fun w g hg => ⟨g ^ p ^ M, hN ((p ^ M) • w) _ ⟨pow_mem_piece_nsmul Gb hg _, ?_⟩, map_pow _ _ _⟩)
      ⟨0, zero_mem _, by rw [map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩ ?_
    · obtain ⟨-, s, hs, y, e⟩ := h1 w g hg
      refine ⟨s ^ p ^ M, hpowS w s hs _, Ideal.Quotient.mk _ D.C.monomial ^ (p ^ M - M) * y ^ p ^ M, ?_⟩
      rw [map_pow, e, add_pow_prime_pow_of_natCast_eq_zero hp.out h0, map_pow, pow_one, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hq]
    · rintro a b ⟨a', ha, e⟩ ⟨b', hb, e'⟩
      exact ⟨a' + b', add_mem ha hb, by rw [map_add, map_add, add_pow_prime_pow_of_natCast_eq_zero hp.out h0, e, e']⟩
  have hπM : ∀ z : D.Rb, D.πRb ^ M * z ∈ N := by
    refine isHomogeneous_induction_on hInv _ (fun w z hz => hN (M • dπ + w) _ ⟨Gb.mul _ _ _ _ (pow_mem_piece_nsmul Gb hπ M) hz, 0, zero_mem _, D.ιb z, ?_⟩)
      (by simp) fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
    rw [map_mul, map_pow, D.hπb, map_zero, zero_add]
  let U : Subring (D.S ⧸ Ideal.span {(p : D.S)}) :=
    { carrier := {z | ∃ a ∈ N, ∃ y, z = D.ιb a + Ideal.Quotient.mk _ D.C.monomial ^ M * y}
      zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
      one_mem' := ⟨1, hN1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, y, rfl⟩ ⟨b, hb, y', rfl⟩
        exact ⟨a + b, add_mem ha hb, y + y', by rw [map_add]; ring⟩
      neg_mem' := by
        rintro _ ⟨a, ha, y, rfl⟩
        exact ⟨-a, neg_mem ha, -y, by rw [map_neg]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, y, rfl⟩ ⟨b, hb, y', rfl⟩
        exact ⟨a * b, hNmul a ha b hb, y * D.ιb b + D.ιb a * y' + Ideal.Quotient.mk _ D.C.monomial ^ M * y * y',
          by rw [map_mul]; ring⟩ }
  have hU := mem_subring_of_isPBasis D.C.fpair.2.2 M U
    (fun i => ⟨xb i, hN _ _ ⟨hw i, D.C.coord i, 𝒢.ht i, 0, by simp [hxb]⟩, 0, by rw [hxb, mul_zero, add_zero]; rfl⟩) hp.out h0
    (fun z => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨g, y, e⟩ := (D.modπb 1).1 s
      obtain ⟨a, ha, e'⟩ := hpow g
      refine ⟨a, ha, Ideal.Quotient.mk _ D.C.monomial ^ (p ^ M - M) * Ideal.Quotient.mk _ y ^ p ^ M, ?_⟩
      rw [sub_eq_iff_eq_add'] at e
      rw [e, add_pow_prime_pow_of_natCast_eq_zero hp.out h0, e', pow_one, map_mul, mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hq])
  have hrN : r ∈ N := by
    obtain ⟨a, ha, y, e⟩ := hU (D.ιb r)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz⟩ := (D.modπb M).2 (r - a) ⟨y, by rw [map_sub, e, map_mul, map_pow]; ring⟩
    rw [show r = a + D.πRb ^ M * z by rw [← hz]; ring]
    exact add_mem ha (hπM z)
  have split : ∃ a ∈ homogeneousModPowSubgroup D 𝒢 Gb M l, ((r - a : D.Rb) : Kb) ∈ ⨆ (w) (_ : w ≠ l), Gb.pc w := by
    refine AddSubgroup.iSup_induction
      (C := fun r => ∃ a ∈ homogeneousModPowSubgroup D 𝒢 Gb M l, ((r - a : D.Rb) : Kb) ∈ ⨆ (w) (_ : w ≠ l), Gb.pc w) _ hrN (fun w b hb => ?_)
      ⟨0, zero_mem _, by simp⟩ ?_
    · by_cases e : w = l
      · subst e; exact ⟨b, hb, by simp⟩
      · exact ⟨0, zero_mem _, by
          rw [sub_zero]; exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem e hb.1)⟩
    · rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
      refine ⟨a + b, add_mem ha hb, ?_⟩
      rw [show x + y - (a + b) = (x - a) + (y - b) by ring]
      exact add_mem h h'
  obtain ⟨a, ha, h⟩ := split
  have hz : ((r - a : D.Rb) : Kb) = 0 :=
    (Submodule.disjoint_def.1 (Gb.indep l)) _ (sub_mem hr ha.1) h
  rw [show r = a from sub_eq_zero.1 (Subtype.ext hz)]
  exact ha

def gradedMod : GradedModPowers D.S D.C.completionIdeal j := ⟨𝒢.𝒜, 𝒢.graded, 𝒢.closed⟩

theorem monomial_pow_mul_mem_completionIdeal_pow (M : ℕ) (y : D.S) : D.C.monomial ^ M * y ∈ D.C.completionIdeal ^ M := by
  have h : D.C.monomial ∈ D.C.completionIdeal := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h M)

theorem mem_span_natCast_of_forall_sub_mem_completionIdeal_pow (z : D.S) (h : ∀ M, ∃ u : D.S, z - (p : D.S) * u ∈ D.C.completionIdeal ^ M) : z ∈ Ideal.span {(p : D.S)} := by
  have := D.C.noeth
  have hc : IsAdicComplete D.C.completionIdeal D.S := D.C.complete
  have hq := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.isAdicComplete_map_quotient D.C.completionIdeal hc (Ideal.span {(p : D.S)})).toIsHausdorff
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine hq.haus _ fun M => ?_
  obtain ⟨u, hu⟩ := h M
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem, sub_zero, ← Ideal.map_pow]
  have e : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) z = Ideal.Quotient.mk _ (z - (p : D.S) * u) :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨u, by ring⟩)
  rw [e]
  exact Ideal.mem_map_of_mem _ hu

theorem exists_mem_homogeneous_mk_eq_tiltToChartQuotient (hl : ∀ (M : ℕ) (l : Fin j → ℤ) (r : D.Rb), (r : Kb) ∈ Gb.pc l → r ∈ homogeneousModPowSubgroup D 𝒢 Gb M l)
    (l : Fin j → ℤ) (a : D.Rb) (ha : (a : Kb) ∈ Gb.pc l) : ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = D.ιb a := by
  have hc : IsAdicComplete D.C.completionIdeal D.S := D.C.complete
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb a)
  obtain ⟨c, hcl, hcM⟩ := exists_mem_homogeneous_eq_homogeneousProj_of_isPrecomplete (gradedMod D 𝒢) hc.toIsPrecomplete l s
  refine ⟨c, hcl, Eq.trans (Ideal.Quotient.eq.2 (mem_span_natCast_of_forall_sub_mem_completionIdeal_pow D _ fun M => ?_)) hs⟩
  obtain ⟨-, s', hs', y, e⟩ := hl M l a ha
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have e0 : s - (s' + D.C.monomial ^ M * y) ∈ Ideal.span {(p : D.S)} := by
    rw [← Ideal.Quotient.eq, hs, e, map_add, map_mul, map_pow]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 e0
  have e1 : s - s' - (p : D.S) * u ∈ D.C.completionIdeal ^ M := by
    have : s - s' - (p : D.S) * u = D.C.monomial ^ M * y := by linear_combination -hu
    rw [this]; exact monomial_pow_mul_mem_completionIdeal_pow D M y
  obtain ⟨v, hv⟩ := homogeneousProj_congr_mod_natCast_mul (gradedMod D 𝒢) M p l (c' := s') e1 (hcM M) (homogeneousProj_mk_of_mem (gradedMod D 𝒢) M hs').symm
  refine ⟨v - u, ?_⟩
  have : c - s - (p : D.S) * (v - u) = (c - s' - (p : D.S) * v) - (s - s' - (p : D.S) * u) := by ring
  rw [this]; exact Ideal.sub_mem _ hv e1

theorem exists_tiltToChartQuotient_sub_mem_monomial_pow (hInv : Gb.IsHomogeneous D.Rb)
    (c1 : ∀ (l : Fin j → ℤ) (a : D.Rb), (a : Kb) ∈ Gb.pc l → ∃ s ∈ 𝒢.𝒜 l, Ideal.Quotient.mk _ s = D.ιb a)
    (l : Fin j → ℤ) (s : D.S) (hs : s ∈ 𝒢.𝒜 l) (M : ℕ) : ∃ a : D.Rb, (a : Kb) ∈ Gb.pc l ∧
      ∃ y : D.S, Ideal.Quotient.mk _ s - D.ιb a = Ideal.Quotient.mk _ (D.C.monomial ^ M * y) := by
  obtain ⟨a', y, e⟩ := (D.modπb M).1 s
  have key : ∀ a' : D.Rb, ∃ a : D.Rb, (a : Kb) ∈ Gb.pc l ∧ ∃ s' c : D.S, Ideal.Quotient.mk _ s' = D.ιb a' ∧
      Ideal.Quotient.mk _ c = D.ιb a ∧
      Ideal.Quotient.mk (D.C.completionIdeal ^ M) c = homogeneousProj (gradedMod D 𝒢) M l (Ideal.Quotient.mk (D.C.completionIdeal ^ M) s') := by
    refine isHomogeneous_induction_on hInv _ (fun w b hb => ?_)
      ⟨0, zero_mem _, 0, 0, by rw [map_zero, map_zero], by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩ ?_
    · obtain ⟨s', hs', e'⟩ := c1 w b hb
      by_cases ew : w = l
      · subst ew; exact ⟨b, hb, s', s', e', e', (homogeneousProj_mk_of_mem (gradedMod D 𝒢) M hs').symm⟩
      · exact ⟨0, zero_mem _, s', 0, e', by rw [map_zero, map_zero], by rw [homogeneousProj_mk_of_ne (gradedMod D 𝒢) M hs' ew, map_zero]⟩
    · rintro a b ⟨a₁, h₁, s₁, c₁, e₁, f₁, g₁⟩ ⟨a₂, h₂, s₂, c₂, e₂, f₂, g₂⟩
      exact ⟨a₁ + a₂, add_mem h₁ h₂, s₁ + s₂, c₁ + c₂, by rw [map_add, map_add, e₁, e₂], by rw [map_add, map_add, f₁, f₂],
        by rw [map_add, map_add, map_add, g₁, g₂]⟩
  obtain ⟨a, ha, s', c, e1, e2, e3⟩ := key a'
  have e0 : s - s' - D.C.monomial ^ M * y ∈ Ideal.span {(p : D.S)} := by
    rw [← Ideal.Quotient.eq, map_sub, e1, e]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 e0
  have e4 : s - s' - (p : D.S) * u ∈ D.C.completionIdeal ^ M := by
    have : s - s' - (p : D.S) * u = D.C.monomial ^ M * y := by linear_combination -hu
    rw [this]; exact monomial_pow_mul_mem_completionIdeal_pow D M y
  obtain ⟨v, hv⟩ := homogeneousProj_congr_mod_natCast_mul (gradedMod D 𝒢) M p l (c := s) e4 (homogeneousProj_mk_of_mem (gradedMod D 𝒢) M hs).symm e3
  obtain ⟨a₀, b₀, hab⟩ := exists_eq_mul_add_pow_mul_of_mem_span_pair_pow (ρ := (p : D.S)) (x := D.C.monomial) M hv
  refine ⟨a, ha, b₀, ?_⟩
  rw [← e2, ← map_sub, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton'.2 ⟨v + a₀, by linear_combination -hab⟩

theorem isGradedChartMap_tiltToChartQuotient (hInv : Gb.IsHomogeneous D.Rb) (xb : Fin D.n → D.Rb) (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))
    (hw : ∀ l, ((xb l : D.Rb) : Kb) ∈ Gb.pc (𝒢.wt l)) {dπ : Fin j → ℤ} (hπ : ((D.πRb : D.Rb) : Kb) ∈ Gb.pc dπ)
    (h1 : ∀ (w : Fin j → ℤ) (b : D.Rb), (b : Kb) ∈ Gb.pc w → b ∈ homogeneousModPowSubgroup D 𝒢 Gb 1 w) :
    IsGradedChartMap 𝒢 Gb D.Rb (p : D.S) D.ιb :=
  have c1 := exists_mem_homogeneous_mk_eq_tiltToChartQuotient D 𝒢 Gb (mem_homogeneousModPowSubgroup_of_mem_piece D 𝒢 Gb hInv xb hxb hw hπ h1)
  ⟨c1, exists_tiltToChartQuotient_sub_mem_monomial_pow D 𝒢 Gb hInv c1⟩

theorem isGradedDoubleChart_of_isGradedChartMap (G : TorusGrading Λ K j) (hR : G.IsHomogeneous D.R) (hι : IsGradedChartMap 𝒢 G D.R (D.C.definingEquation p) D.ι)
    (hInv : Gb.IsHomogeneous D.Rb) (xb : Fin D.n → D.Rb) (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))
    (hw : ∀ l, ((xb l : D.Rb) : Kb) ∈ Gb.pc (𝒢.wt l)) {dπ : Fin j → ℤ} (hπ : ((D.πRb : D.Rb) : Kb) ∈ Gb.pc dπ)
    (he : ∀ (w : Fin j → ℤ) (b : D.Rb), (b : Kb) ∈ Gb.pc w →
      ∃ a : D.R, (a : K) ∈ G.pc w ∧ D.e1 a = Ideal.Quotient.mk _ b) : IsGradedDoubleChart G Gb D := by
  refine ⟨hR, hInv, 𝒢, hι, isGradedChartMap_tiltToChartQuotient D 𝒢 Gb hInv xb hxb hw hπ fun w b hb => ⟨hb, ?_⟩⟩
  obtain ⟨a, ha, e⟩ := he w b hb
  obtain ⟨s, hs, es⟩ := hι.1 w a ha
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D.ιb b)
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 (D.same1 a b s sb es hsb e)
  refine ⟨s, hs, Ideal.Quotient.mk _ (-c₂), ?_⟩
  rw [← hsb, ← map_pow, ← map_mul, ← map_add, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton'.2 ⟨-c₁, by linear_combination -hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
