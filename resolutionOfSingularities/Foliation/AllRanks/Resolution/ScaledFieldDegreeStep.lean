import Foliation.AllRanks.Resolution.TransformsNearPrime
namespace Foliation.AllRanks.Resolution.TransformNear end Foliation.AllRanks.Resolution.TransformNear

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution TransformNear

namespace InvariantDrop

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway}
variable {q1 : Ideal ci.chartRing} [hq1 : q1.IsPrime]

lemma _root_.Foliation.AllRanks.Resolution.TransformNear.memNear_of_mul_left_of_notMem {I : Ideal ci.chartRing} {u : ci.chartRing} (hu : u ∉ q1) {z : ci.AdjoinRadicalAway}
    (h : TransformNear.MemNear ci q1 I ((u : ci.AdjoinRadicalAway) * z)) : TransformNear.MemNear ci q1 I z := by
  obtain ⟨u', hu', m, hm, e⟩ := h
  exact ⟨u' * u, fun h => (hq1.mem_or_mem h).elim hu' hu, m, hm, by
    simp only [MulMemClass.coe_mul, e]; ring⟩

lemma _root_.Foliation.AllRanks.Resolution.TransformNear.memNear_sum {I : Ideal ci.chartRing} {ι : Type*} (s : Finset ι) (z : ι → ci.AdjoinRadicalAway)
    (h : ∀ i ∈ s, TransformNear.MemNear ci q1 I (z i)) : TransformNear.MemNear ci q1 I (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TransformNear.memNear_zero (ci := ci) (q1 := q1) (I := I))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact TransformNear.memNear_add (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable (D1 : DerivationDatum ci.chartRing)

lemma exists_act_eq_actionLocal_of_mem_chartFields (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    {T : Fin Δ.rank → ci.AdjoinRadicalAway} (hT : T ∈ ci.chartFields) :
    ∃ η : Fin D1.rank → ci.chartRing, ∀ f : ci.chartRing, ((D1.action η f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt T (f : ci.AdjoinRadicalAway) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ci.chartRing).mp hT
  refine ⟨fun i => c (Fin.cast h i), fun f => ?_⟩
  rw [← hc]
  have e1 : ∑ i, c i • ci.chartBasis i = ∑ i : Fin D1.rank, c (Fin.cast h i) • ci.chartBasis (Fin.cast h i) :=
    (Fintype.sum_equiv (finCongr h) _ _ (fun i => rfl)).symm
  rw [e1]
  have e2 : (∑ i : Fin D1.rank, c (Fin.cast h i) • ci.chartBasis (Fin.cast h i)) =
      ∑ i : Fin D1.rank, ((c (Fin.cast h i) : ci.chartRing) : ci.AdjoinRadicalAway) • ci.chartBasis (Fin.cast h i) := rfl
  rw [e2, ChartDatum.actionLocal_sum_smul]
  unfold DerivationDatum.action
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, hDD]

theorem hasDegNear_scaledField (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (S' : Set (ci.chartRing × ℚ)) (ι' : ℚ) (hι : 0 ≤ ι') {j : ℕ} (z : Fin j → ci.chartRing)
    (Y : Fin j → Fin D1.rank → ci.chartRing) (u0 : ci.chartRing) (hu0 : u0 ∉ q1)
    (hYz : ∀ l i, D1.action (Y l) (z i) = if l = i then u0 else 0)
    (hG : ∀ η : Fin D1.rank → ci.chartRing, (∀ i, D1.action η (z i) = 0) → D1.HasDegree (reesOfGens S') η ι')
    (d : Fin j → ℚ) (hY : ∀ i, D1.HasDegreeAt q1 (reesOfGens S') (Y i) (d i))
    {T : Fin Δ.rank → ci.AdjoinRadicalAway} (hT : T ∈ ci.chartFields)
    (hc : ∀ i, TransformNear.MemNear ci q1 (reesOfGens S' (d i)) (ci.actionLocal Dt T (z i : ci.AdjoinRadicalAway))) :
    ∀ e, ∀ m ∈ reesOfGens S' e, TransformNear.MemNear ci q1 (reesOfGens S' (e - ι')) (ci.actionLocal Dt T (m : ci.AdjoinRadicalAway)) := by
  obtain ⟨η, hη⟩ := exists_act_eq_actionLocal_of_mem_chartFields D1 h hDD hT
  intro e m hm

  letI : CommRing ci.chartRing := ci.chartRing.toCommRing
  letI : SMul ci.chartRing (Fin D1.rank → ci.chartRing) := ⟨fun a f i => a * f i⟩
  set θ' : Fin D1.rank → ci.chartRing :=
    (u0 • η : Fin D1.rank → ci.chartRing) -
      ∑ i, (D1.action η (z i) • Y i : Fin D1.rank → ci.chartRing) with hθ'
  have hkill : ∀ l, D1.action θ' (z l) = 0 := by
    intro l
    rw [hθ', act_sub_left, act_smul_left, act_sum_left]
    simp only [act_smul_left, hYz]
    simp [Finset.sum_ite_eq', mul_comm]
  have h1 : D1.action θ' m ∈ reesOfGens S' (e - ι') := hG θ' hkill e m hm

  have hsplit : u0 * D1.action η m = D1.action θ' m + ∑ i, D1.action η (z i) * D1.action (Y i) m := by
    rw [hθ', act_sub_left, act_smul_left, act_sum_left]
    simp only [act_smul_left]
    ring
  apply memNear_of_mul_left_of_notMem hu0
  rw [← hη, ← MulMemClass.coe_mul, hsplit, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum]
  refine TransformNear.memNear_add (TransformNear.memNear_of_mem h1) (TransformNear.memNear_sum _ _ (fun i _ => ?_))
  rw [MulMemClass.coe_mul]
  obtain ⟨v, hv, hvY⟩ := hY i e m hm
  have hci := hc i
  rw [← hη] at hci
  have hprod := memNear_mul (S' := S') hci (TransformNear.memNear_of_mem (q1 := q1) hvY)
  have hprod' : TransformNear.MemNear ci q1 (reesOfGens S' (e - ι')) (((D1.action η (z i) : ci.chartRing) : ci.AdjoinRadicalAway) *
      ((v * D1.action (Y i) m : ci.chartRing) : ci.AdjoinRadicalAway)) :=
    TransformNear.memNear_mono (rees_le_rees_of_le S' (by linarith)) hprod
  rw [MulMemClass.coe_mul] at hprod'
  apply memNear_of_mul_left_of_notMem hv
  have : (v : ci.AdjoinRadicalAway) * (((D1.action η (z i) : ci.chartRing) : ci.AdjoinRadicalAway) * ((D1.action (Y i) m : ci.chartRing) : ci.AdjoinRadicalAway)) =
      ((D1.action η (z i) : ci.chartRing) : ci.AdjoinRadicalAway) * ((v : ci.AdjoinRadicalAway) * ((D1.action (Y i) m : ci.chartRing) : ci.AdjoinRadicalAway)) := by ring
  rw [this]; exact hprod'

theorem memNear_chartTransform_act (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (S' : Set (ci.chartRing × ℚ)) (ι' : ℚ) (hι : 0 ≤ ι') (k : ℕ) (θ : Fin Δ.rank → M)
    (hT : TransformFormula.scaledField Δ k θ ci ∈ ci.chartFields)
    (hl : ci.actionLocal Dt (TransformFormula.scaledField Δ k θ ci) ci.radical * ci.radicalInv ∈ ci.chartRing)
    (hdeg : ∀ e, ∀ m ∈ reesOfGens S' e, TransformNear.MemNear ci q1 (reesOfGens S' (e - ι')) (ci.actionLocal Dt (TransformFormula.scaledField Δ k θ ci) (m : ci.AdjoinRadicalAway)))
    (y : M) (e : ℚ) (n : ℤ) (hy : TransformNear.MemNear ci q1 (reesOfGens S' e) (chartTransform ci y n)) :
    TransformNear.MemNear ci q1 (reesOfGens S' (e - ι')) (chartTransform ci (Δ.action θ y) (n - k)) := by
  obtain ⟨u, hu, m, hm, hmu⟩ := hy
  obtain ⟨η, hη⟩ := exists_act_eq_actionLocal_of_mem_chartFields D1 h hDD hT
  set T := TransformFormula.scaledField Δ k θ ci
  set L : ci.chartRing := ⟨_, hl⟩

  have hs := TransformFormula.actionLocal_scaledField_transform Δ ci Dt hext k θ y n
  have key : (u : ci.AdjoinRadicalAway) * (u : ci.AdjoinRadicalAway) * chartTransform ci (Δ.action θ y) (n - k) =
      (u : ci.AdjoinRadicalAway) * ci.actionLocal Dt T (m : ci.AdjoinRadicalAway) - ((D1.action η u : ci.chartRing) : ci.AdjoinRadicalAway) * (m : ci.AdjoinRadicalAway)
        + ((n : ci.chartRing) : ci.AdjoinRadicalAway) * (L : ci.AdjoinRadicalAway) * (u : ci.AdjoinRadicalAway) * (m : ci.AdjoinRadicalAway) := by
    have hTm : ci.actionLocal Dt T (m : ci.AdjoinRadicalAway) = (u : ci.AdjoinRadicalAway) * ci.actionLocal Dt T (chartTransform ci y n) +
        chartTransform ci y n * ci.actionLocal Dt T (u : ci.AdjoinRadicalAway) := by
      rw [hmu, TransformFormula.actionLocal_mul]
    rw [hTm, hη, hmu]
    unfold chartTransform at hs ⊢
    rw [hs]
    simp only [L]
    push_cast
    ring
  apply memNear_of_mul_left_of_notMem (fun h => (hq1.mem_or_mem h).elim hu hu : u * u ∉ q1)
  rw [MulMemClass.coe_mul, key]
  have hm' : m ∈ reesOfGens S' (e - ι') := rees_le_rees_of_le S' (by linarith) hm
  refine TransformNear.memNear_add (TransformNear.memNear_add (TransformNear.memNear_mul_left u (hdeg e m hm)) ?_) ?_
  · have := TransformNear.memNear_of_mem (q1 := q1) (Ideal.mul_mem_left _ (-(D1.action η u)) hm')
    simpa [sub_eq_add_neg, MulMemClass.coe_mul] using this
  · have := TransformNear.memNear_of_mem (q1 := q1) (Ideal.mul_mem_left _ ((n : ci.chartRing) * L * u) hm')
    simpa [MulMemClass.coe_mul, mul_assoc] using this

end InvariantDrop

end Foliation.AllRanks.Resolution

end
