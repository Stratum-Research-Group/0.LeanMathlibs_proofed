import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartRingAdicTopology
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartLocalization

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

private noncomputable def localizationEquivAmbientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    S.S ≃+* S.ambientSubring :=
  RingEquiv.ofBijective
    ({ toFun := fun s => ⟨((s : l) : Ω), Subalgebra.mem_map.2 ⟨(s : l), s.2, rfl⟩⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : S.S →+* S.ambientSubring)
    ⟨fun a b h => by
      have h' := congrArg (fun z : S.ambientSubring => (z : Ω)) h
      exact Subtype.ext (Subtype.ext h'), fun f => by
      obtain ⟨y, hy, hyf⟩ := Subalgebra.mem_map.1 f.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyf⟩⟩

private lemma coe_chartEquiv_apply {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (s : S.S) :
    ((localizationEquivAmbientSubring p w S s : S.ambientSubring) : Ω) = ((s : l) : Ω) := rfl

private lemma mem_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (x : Ω)
    (hx : x ∈ S.ambientSubring) : x ∈ l := by
  obtain ⟨y, _, hyx⟩ := Subalgebra.mem_map.1 hx
  rw [← hyx]; exact y.2

private lemma absoluteCoords_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) : S.absoluteCoords p w i ∈ S.ambientSubring := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, CoordinateChart.boundary]
      exact Subalgebra.mem_map.2 ⟨_, (S.x j').2, rfl⟩
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]
      exact Subalgebra.mem_map.2 ⟨_, (S.y j').2, rfl⟩
  · simp only [CoordinateChart.absoluteCoords, Fin.append_right]
    exact Subalgebra.mem_map.2 ⟨_, (S.W j).2, rfl⟩

private lemma restrict_apply {κ : Subfield Ω} (l : IntermediateField κ Ω) (x : l) : Desingularization.restrict w l x = w (x : Ω) := rfl

private lemma exists_pos_mul_le_sum_pMonomial_of_isThick {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (hT : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) (hC : IsCoordPBasis p w S) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → Ω), (∀ I, a I ∈ S.ambientSubring) →
      ∀ I, c * w (a I) ^ p ≤ w (∑ J, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) J * a J ^ p) := by
  classical
  set n := Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s
  set t := S.absoluteCoords p w
  have htl : ∀ i, t i ∈ l := fun i => mem_of_mem_ambientSubring p w S _ (absoluteCoords_mem_ambientSubring p w S i)
  let tl : Fin n → l := fun i => ⟨t i, htl i⟩
  let b : (Fin n → Fin p) → l := fun I => PBasisAndFrobeniusFiniteness.pMonomial p tl I
  have hb : ∀ I, ((b I : l) : Ω) = PBasisAndFrobeniusFiniteness.pMonomial p t I := by
    intro I; simp [b, PBasisAndFrobeniusFiniteness.pMonomial, tl]; rfl
  let eqv := Fintype.equivFin (Fin n → Fin p)
  have hind : ThickLocalUniformization.IsPIndependent p (fun j => b (eqv.symm j)) := by
    intro a ha
    have hfr : IsFractionRing S.S l := S.regm.choose_spec.2.1
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S.S) Finset.univ a
    choose r hr using fun j => hd j (Finset.mem_univ j)
    have hd0 : ((d : S.S) : l) ≠ 0 := by
      intro h0
      have : (d : S.S) = 0 := Subtype.ext h0
      exact nonZeroDivisors.coe_ne_zero d this
    have hsum : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * (((r (eqv I) : S.S) : l) : Ω) ^ p = 0 := by
      have e1 : ∀ I, (((r (eqv I) : S.S) : l) : Ω) = (((d : S.S) : l) : Ω) * ((a (eqv I) : l) : Ω) := by
        intro I
        have := hr (eqv I)
        rw [Algebra.smul_def] at this
        have h2 : ((r (eqv I) : S.S) : l) = ((d : S.S) : l) * a (eqv I) := this
        rw [h2]; rfl
      simp_rw [e1, mul_pow, ← hb]
      have : ∑ I, ((b I : l) : Ω) * ((((d : S.S) : l) : Ω) ^ p * ((a (eqv I) : l) : Ω) ^ p) =
          (((d : S.S) : l) : Ω) ^ p * (((∑ j, b (eqv.symm j) * a j ^ p : l)) : Ω) := by
        have e3 : (((∑ j, b (eqv.symm j) * a j ^ p : l)) : Ω) =
            ∑ I, ((b I : l) : Ω) * ((a (eqv I) : l) : Ω) ^ p := by
          push_cast
          exact (Fintype.sum_equiv eqv _ _ (fun I => by simp)).symm
        rw [e3, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring
      rw [this, ha]; simp
    have hz := hC.2 (fun I => (((r (eqv I) : S.S) : l) : Ω))
      (fun I => Subalgebra.mem_map.2 ⟨_, (r (eqv I)).2, rfl⟩) hsum
    intro j
    have h1 : (((r j : S.S) : l) : Ω) = 0 := by simpa using hz (eqv.symm j)
    have h2 : ((r j : S.S) : l) = 0 := Subtype.ext h1
    have h3 := hr j
    rw [Algebra.smul_def] at h3
    have h4 : ((d : S.S) : l) * a j = 0 := h3.symm.trans h2
    exact (mul_eq_zero.1 h4).resolve_left hd0
  obtain ⟨c, hc, hcb⟩ := hT _ _ hind
  refine ⟨c, hc, fun a ha I => ?_⟩
  have hal : ∀ I, a I ∈ l := fun I => mem_of_mem_ambientSubring p w S _ (ha I)
  let al : Fin (Fintype.card (Fin n → Fin p)) → l := fun j => ⟨a (eqv.symm j), hal _⟩
  have := hcb al (eqv I)
  rw [restrict_apply, restrict_apply] at this
  have e2 : (((∑ j, b (eqv.symm j) * al j ^ p : l)) : Ω) = ∑ J, PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p := by
    push_cast
    rw [← eqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [al, hb]
  rw [e2] at this
  simpa [al] using this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartLocalization

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem chartRingLocalNoetherianAdicFiner : ChartRingLocalNoetherianAdicFiner.{u} p := by
  intro Ω _ _ _ w _ κ l _ _ hT S hC
  classical
  obtain ⟨hreg, -, -, hle, hmax, -, -⟩ := S.regm
  have := hreg
  let e := ChartLocalization.localizationEquivAmbientSubring p w S
  have : IsRegularLocalRing S.ambientSubring := IsRegularLocalRing.of_ringEquiv e
  have hdom : ∀ f : S.ambientSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1) := by
    intro f
    obtain ⟨s, rfl⟩ := e.surjective f
    refine ⟨hle s, ?_⟩
    have h1 := hmax s
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
    rw [isUnit_map_iff e s]
    exact h1
  obtain ⟨c, hc, hcb⟩ := ChartLocalization.exists_pos_mul_le_sum_pMonomial_of_isThick p w S hT hC
  have hpm : ∀ I, PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) I ∈ S.ambientSubring := fun I =>
    Subring.prod_mem _ fun i _ => Subring.pow_mem _ (ChartLocalization.absoluteCoords_mem_ambientSubring p w S i) _
  have key : ∀ n : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ f : S.ambientSubring, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal S.ambientSubring ^ (p ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨1, one_pos, fun f hf => by simpa using (hdom f).2.2 hf⟩
    | succ n ih =>
      obtain ⟨ε, hε, hεf⟩ := ih
      refine ⟨c * ε ^ p, mul_pos hc (pow_pos hε _), fun f hf => ?_⟩
      obtain ⟨a, ha, hfa⟩ := hC.1 (f : Ω) f.2
      have hsmall : ∀ I, w (a I) < ε := by
        intro I
        have h1 := hcb a ha I
        rw [← hfa] at h1
        have h2 : c * w (a I) ^ p < c * ε ^ p := h1.trans_lt hf
        have h3 : w (a I) ^ p < ε ^ p := lt_of_mul_lt_mul_left h2 hc.le
        exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (Fact.out : p.Prime).ne_zero).1 h3
      have hfeq : f = ∑ I, (⟨_, hpm I⟩ : S.ambientSubring) * (⟨a I, ha I⟩ : S.ambientSubring) ^ p := by
        apply Subtype.ext
        rw [hfa]
        push_cast
        rfl
      rw [hfeq]
      refine Ideal.sum_mem _ fun I _ => Ideal.mul_mem_left _ _ ?_
      rw [pow_succ, pow_mul]
      exact Ideal.pow_mem_pow (hεf _ (hsmall I)) p
  refine ⟨inferInstance, inferInstance, hdom, fun k => ?_⟩
  obtain ⟨ε, hε, h⟩ := key k
  have hk : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact ⟨ε, hε, fun f hf => Ideal.pow_le_pow_right hk (h f hf)⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
