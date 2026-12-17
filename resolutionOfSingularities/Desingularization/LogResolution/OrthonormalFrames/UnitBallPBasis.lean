import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisPowSpan
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section

theorem exists_finite_generators_ker {F R : Type*} [Field F] [CommRing R] {σ : Type*} [Finite σ]
    (φ : MvPolynomial σ F →+* R) :
    ∃ (nf : ℕ) (f : Fin nf → MvPolynomial σ F), ∀ G, φ G = 0 ↔ G ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker φ) : (RingHom.ker φ).FG)
  refine ⟨s.card, fun i => ((s.equivFin.symm i : s) : MvPolynomial σ F), fun G => ?_⟩
  have hr : Set.range (fun i : Fin s.card => ((s.equivFin.symm i : s) : MvPolynomial σ F)) =
      (s : Set (MvPolynomial σ F)) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hz; exact ⟨s.equivFin ⟨z, hz⟩, by simp⟩
  rw [hr, ← RingHom.mem_ker]
  show G ∈ RingHom.ker φ ↔ G ∈ Submodule.span (MvPolynomial σ F) (s : Set (MvPolynomial σ F))
  rw [hs]

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBall (K' : Subfield P) : Subring P where
  carrier := {c | c ∈ K' ∧ ‖c‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨K'.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨K'.one_mem, by rw [norm_one]⟩
  add_mem' {a b} ha hb := ⟨K'.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨K'.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  neg_mem' {a} ha := ⟨K'.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def unitBallMaximalIdeal (K' : Subfield P) : Ideal (unitBall K') where
  carrier := {c | ‖(c : P)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖((a : P) + b)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max (a : P) b).trans_lt (max_lt ha hb)
  zero_mem' := by show ‖((0 : unitBall K') : P)‖ < 1; simp
  smul_mem' c {x} hx := by
    show ‖((c : P) * x)‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2.2) hx

instance instIsMaximalUnitBallMaximalIdeal (K' : Subfield P) : (unitBallMaximalIdeal K').IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have : ‖((1 : unitBall K') : P)‖ < 1 := h
    simp at this
  · have hx1 : ‖(x : P)‖ = 1 := le_antisymm x.2.2 (not_lt.1 hx)
    have hx0 : (x : P) ≠ 0 := by intro h0; rw [h0, norm_zero] at hx1; exact zero_ne_one hx1
    let y : unitBall K' := ⟨(x : P)⁻¹, K'.inv_mem x.2.1, by rw [norm_inv, hx1, inv_one]⟩
    have hyx : y * x = 1 := Subtype.ext (by show (x : P)⁻¹ * x = 1; exact inv_mul_cancel₀ hx0)
    rw [← hyx]; exact J.mul_mem_left y hxJ

theorem exists_degree_bound_of_norm_eval_lt_one (K' : Subfield P) {M : ℕ} (x : Fin M → P) :
    ∃ N : ℕ, ∀ G : MvPolynomial (Fin M) P, (∀ I, G.coeff I ∈ K' ∧ ‖G.coeff I‖ ≤ 1) →
      ‖MvPolynomial.eval x G‖ < 1 → ∃ (r : ℕ) (R H : Fin r → MvPolynomial (Fin M) P),
        (∀ s I, (R s).coeff I ∈ K' ∧ ‖(R s).coeff I‖ ≤ 1 ∧ (H s).coeff I ∈ K' ∧ ‖(H s).coeff I‖ ≤ 1) ∧
        (∀ s, (R s).totalDegree ≤ N ∧ ‖MvPolynomial.eval x (R s)‖ < 1) ∧
        ∀ I, ‖(G - ∑ s, H s * R s).coeff I‖ < 1 := by
  classical
  set O := unitBall K' with hO
  let π : O →+* O ⧸ unitBallMaximalIdeal K' := Ideal.Quotient.mk (unitBallMaximalIdeal K')
  let ι : MvPolynomial (Fin M) O →+* MvPolynomial (Fin M) P := MvPolynomial.map O.subtype
  let B : Set (MvPolynomial (Fin M) (O ⧸ unitBallMaximalIdeal K')) :=
    {Gb | ∃ G : MvPolynomial (Fin M) O, ‖MvPolynomial.eval x (ι G)‖ < 1 ∧ MvPolynomial.map π G = Gb}
  letI : Field (O ⧸ unitBallMaximalIdeal K') := Ideal.Quotient.field (unitBallMaximalIdeal K')
  have : IsNoetherianRing (O ⧸ unitBallMaximalIdeal K') := inferInstance
  have : IsNoetherianRing (MvPolynomial (Fin M) (O ⧸ unitBallMaximalIdeal K')) := MvPolynomial.isNoetherianRing
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (Ideal.span B) : (Ideal.span B).FG)
  have hsB : ∀ z ∈ s, ∃ T : Finset (MvPolynomial (Fin M) (O ⧸ unitBallMaximalIdeal K')), (T : Set _) ⊆ B ∧
      z ∈ Ideal.span (T : Set _) := by
    intro z hz
    have hz' : z ∈ Ideal.span B := by rw [← hs]; exact Submodule.subset_span hz
    exact Submodule.mem_span_finite_of_mem_span hz'
  choose! Tz hTzB hTz using hsB
  set T := s.biUnion Tz with hTdef
  have hSubsetUnitBall : (T : Set _) ⊆ B := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.1 hz
    exact hTzB w hw hzw
  have hspan : ∀ Gb ∈ B, Gb ∈ Ideal.span (T : Set (MvPolynomial (Fin M) (O ⧸ unitBallMaximalIdeal K'))) := by
    intro Gb hGb
    have h1 : Gb ∈ Ideal.span B := Submodule.subset_span hGb
    rw [← hs] at h1
    refine (Submodule.span_le.2 ?_) h1
    intro z hz
    exact (Ideal.span_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Tz hz))) (hTz z hz)
  have hTB' : ∀ z ∈ T, ∃ G : MvPolynomial (Fin M) O, ‖MvPolynomial.eval x (ι G)‖ < 1 ∧ MvPolynomial.map π G = z :=
    fun z hz => hSubsetUnitBall (Finset.mem_coe.2 hz)
  choose! Gl hGl1 hGl2 using hTB'
  let r0 := T.card
  let e : Fin r0 → T := fun i => T.equivFin.symm i
  let R : Fin r0 → MvPolynomial (Fin M) P := fun i => ι (Gl (e i))
  refine ⟨Finset.univ.sup fun i => (R i).totalDegree, fun G hG hG1 => ?_⟩
  have hGO : G ∈ Set.range ι := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨G.coeff I, hG I⟩, rfl⟩
  obtain ⟨G', rfl⟩ := hGO
  have hmem : MvPolynomial.map π G' ∈ Ideal.span (Set.range fun i => MvPolynomial.map π (Gl (e i))) := by
    have hr : Set.range (fun i => MvPolynomial.map π (Gl (e i))) = (T : Set _) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩
        show MvPolynomial.map π (Gl (e i)) ∈ (T : Set _)
        rw [hGl2 _ (e i).2]; exact (e i).2
      · intro hz
        refine ⟨T.equivFin ⟨z, hz⟩, ?_⟩
        simp only [e, Equiv.symm_apply_apply]
        exact hGl2 z hz
    rw [hr]
    exact hspan _ ⟨G', hG1, rfl⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin M) π) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  choose H' hH' using fun i => hsurj (c i)
  have hzero : MvPolynomial.map π (G' - ∑ i, H' i * Gl (e i)) = 0 := by
    rw [map_sub, map_sum, ← hc]
    simp only [map_mul, hH']
    exact sub_self _
  refine ⟨r0, R, fun i => ι (H' i), fun i I => ?_, fun i => ⟨Finset.le_sup (f := fun i => (R i).totalDegree)
      (Finset.mem_univ i), hGl1 _ (e i).2⟩, fun I => ?_⟩
  · simp only [R, ι, MvPolynomial.coeff_map]
    exact ⟨((Gl (e i)).coeff I).2.1, ((Gl (e i)).coeff I).2.2, ((H' i).coeff I).2.1, ((H' i).coeff I).2.2⟩
  · have e1 : ι G' - ∑ i, ι (H' i) * R i = ι (G' - ∑ i, H' i * Gl (e i)) := by
      simp only [R, map_sub, map_sum, map_mul]
    rw [e1]
    have h0 := congrArg (MvPolynomial.coeff I) hzero
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem] at h0
    simp only [ι, MvPolynomial.coeff_map]
    exact h0

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

theorem exists_isOrthonormalFlagBasis_apply_zero_zero_eq_one (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hFlagBasis : IsOrthonormalFlagBasis T h A) (hM : 0 < M) (h0 : h ⟨0, hM⟩ = 1) :
    ∃ A' : Matrix (Fin M) (Fin M) P, IsOrthonormalFlagBasis T h A' ∧ ∀ a : Fin M, (a : ℕ) = 0 → A' a a = 1 := by
  classical
  set o : Fin M := ⟨0, hM⟩ with ho
  set d : P := A o o with hd
  have hx0 : ∑ l, A o l * η (h l) = d := by
    rw [Finset.sum_eq_single o]
    · rw [h0, map_one, mul_one]
    · intro l _ hl
      have : o < l := by
        rw [Fin.lt_def]; have := Fin.val_ne_of_ne hl; simp [o] at this ⊢; omega
      rw [hFlagBasis.tri o l this, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ o) h'
  have hd1 : ‖d‖ = 1 := by
    refine le_antisymm (hx0 ▸ hFlagBasis.le o) ?_
    have := hFlagBasis.orth (Pi.single o 1) (fun a => by
      by_cases ha : a = o
      · subst ha; simp [T.K'.one_mem]
      · simp [ha, T.K'.zero_mem]) o
    rw [Pi.single_eq_same, norm_one] at this
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_eq_single o]
    · rw [Pi.single_eq_same, one_mul, hx0]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ o) h'
  have hd0 : d ≠ 0 := by intro h'; rw [h', norm_zero] at hd1; exact zero_ne_one hd1
  have hdK : d⁻¹ ∈ T.K' := T.K'.inv_mem (hFlagBasis.mem o o)
  have hdi : ‖d⁻¹‖ = 1 := by rw [norm_inv, hd1, inv_one]
  let A' : Matrix (Fin M) (Fin M) P := fun a l => if (a : ℕ) = 0 then A a l * d⁻¹ else A a l
  have hrow : ∀ a, ∑ l, A' a l * η (h l) = (if (a : ℕ) = 0 then d⁻¹ else 1) * ∑ l, A a l * η (h l) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases ha : (a : ℕ) = 0 <;> simp only [A', ha, if_true, if_false] <;> ring
  have hcn : ∀ a, ‖(if (a : ℕ) = 0 then d⁻¹ else (1 : P))‖ = 1 := by
    intro a; by_cases ha : (a : ℕ) = 0 <;> simp [ha, hdi]
  have hcK : ∀ a, (if (a : ℕ) = 0 then d⁻¹ else (1 : P)) ∈ T.K' := by
    intro a; by_cases ha : (a : ℕ) = 0 <;> simp [ha, hdK, T.K'.one_mem]
  refine ⟨A', ⟨fun a l => ?_, fun a => ?_, fun a l hal => ?_, fun a => ?_, fun c hc a => ?_⟩, fun a ha => ?_⟩
  · by_cases ha : (a : ℕ) = 0 <;> simp only [A', ha, if_true, if_false]
    · exact T.K'.mul_mem (hFlagBasis.mem a l) hdK
    · exact hFlagBasis.mem a l
  · by_cases ha : (a : ℕ) = 0
    · have hao : a = o := Fin.ext ha
      subst hao
      simp only [A', ha, if_true]
      rw [mul_inv_cancel₀ hd0]
      exact ⟨T.P₀.one_mem, one_ne_zero⟩
    · simp only [A', ha, if_false]; exact hFlagBasis.diag a
  · by_cases ha : (a : ℕ) = 0 <;> simp only [A', ha, if_true, if_false, hFlagBasis.tri a l hal, zero_mul]
  · rw [hrow, norm_mul, hcn, one_mul]; exact hFlagBasis.le a
  · have e1 : ∑ b, c b * ∑ l, A' b l * η (h l) =
        ∑ b, (c b * (if (b : ℕ) = 0 then d⁻¹ else 1)) * ∑ l, A b l * η (h l) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hrow, mul_assoc]
    rw [e1]
    have := hFlagBasis.orth (fun b => c b * (if (b : ℕ) = 0 then d⁻¹ else 1))
      (fun b => T.K'.mul_mem (hc b) (hcK b)) a
    rwa [norm_mul, hcn, mul_one] at this
  · have hao : a = o := Fin.ext ha
    subst hao
    simp only [A', ha, if_true]
    exact mul_inv_cancel₀ hd0

end

section

theorem exists_ringAdjoin_pBasis_of_finset {p : ℕ} {K : Type u} [Field K] [CharP K p] (kst : Subfield K) {e0 e'' : ℕ} (s0 : Fin e0 → kst)
    (ss : Fin e'' → kst) (hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss))
    (hfg : ∃ S : Finset K, Subfield.closure ((kst : Set K) ∪ (S : Set K)) = ⊤)
    {l m : ℕ} (tb : Fin l → K) (y : Fin m → K) (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) (S : Finset K) :
    ∃ (Mg : ℕ) (g : Fin Mg → K), (∀ z ∈ S, ∃ i, g i = z) ∧ (∀ i, ∃ i', g i' = tb i) ∧
      (∀ i, ∃ i', g i' = y i) ∧
      (∀ z : K, ∃ a ∈ Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin kst g, ∃ b ∈ Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin kst g, b ≠ 0 ∧ z = a / b) ∧
      ∃ τA : Fin l ⊕ Fin m → Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ringAdjoin kst g, (∀ i, (τA i : K) = Sum.elim tb y i) ∧
        Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τA := by
  obtain ⟨Mg, g, hS, hτg, hfr, τA, hτA, hpb⟩ := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.existsRingPBasisGenerators p K kst
    (fun i => Sum.elim s0 ss (finSumFinEquiv.symm i)) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.isPBasis_comp_equiv finSumFinEquiv.symm hs) hfg
    (fun i => Sum.elim tb y (finSumFinEquiv.symm i)) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.isPBasis_comp_equiv finSumFinEquiv.symm hτ) S
  refine ⟨Mg, g, hS, fun i => ?_, fun i => ?_, hfr, fun i => τA (finSumFinEquiv i), fun i => ?_,
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.isPBasis_comp_equiv finSumFinEquiv hpb⟩
  · obtain ⟨i', hi'⟩ := hτg (finSumFinEquiv (Sum.inl i))
    exact ⟨i', by rw [hi']; simp⟩
  · obtain ⟨i', hi'⟩ := hτg (finSumFinEquiv (Sum.inr i))
    exact ⟨i', by rw [hi']; simp⟩
  · rw [hτA]; simp

theorem existsUnique_pBasis_expansion_of_isPBasis {p : ℕ} {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (R : Subring K)
    (τ : ι → K) (τA : ι → R) (hτA : ∀ i, (τA i : K) = τ i) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τA) :
    ∀ g ∈ R, ∃! r : (ι → Fin p) → K, (∀ I, r I ∈ R) ∧ g = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * r I ^ p := by
  intro g hg
  obtain ⟨a, ha, hu⟩ := hpb ⟨g, hg⟩
  have hcoe : ∀ b : (ι → Fin p) → R, ((∑ I, (∏ i, τA i ^ (I i : ℕ)) * b I ^ p : R) : K) =
      ∑ I, (∏ i, τ i ^ (I i : ℕ)) * (b I : K) ^ p := by
    intro b
    show R.subtype (∑ I, (∏ i, τA i ^ (I i : ℕ)) * b I ^ p) = _
    simp only [map_sum, map_mul, map_prod, map_pow, Subring.coe_subtype, hτA]
  refine ⟨fun I => (a I : K), ⟨fun I => (a I).2, ?_⟩, ?_⟩
  · have := congrArg Subtype.val ha
    rw [hcoe] at this
    exact this
  · rintro r ⟨hrR, hr⟩
    have h2 := hu (fun I => ⟨r I, hrR I⟩) (Subtype.ext (by rw [hcoe]; exact hr))
    funext I
    exact (congrArg Subtype.val (congrFun h2 I) : _)

end

end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
