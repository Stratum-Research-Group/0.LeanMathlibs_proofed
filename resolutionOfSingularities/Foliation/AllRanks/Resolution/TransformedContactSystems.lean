import Foliation.AllRanks.Resolution.WordInduction
import Foliation.AllRanks.Resolution.ContactStages

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution TransformNear

namespace InvariantDrop

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway}

def IsTransformedContactSystem (D1 : DerivationDatum ci.chartRing) (q1 : Ideal ci.chartRing) : List ci.chartRing → Prop
  | [] => True
  | z :: Z => IsTransformedContactSystem D1 q1 Z ∧ ∃ hZ : Z.length < ci.numContacts,
      D1.nextStageInvariant q1 Z = ((ci.invariant ⟨Z.length, hZ⟩ : ℚ) : WithTop ℚ) ∧
      ∃ u : ci.chartRing, u ∉ q1 ∧ (z : ci.AdjoinRadicalAway) = (u : ci.AdjoinRadicalAway) * ci.chartContact ⟨Z.length, hZ⟩

variable (D1 : DerivationDatum ci.chartRing) (q1 : Ideal ci.chartRing)

lemma invariantList_of_isTransformedContactSystem : ∀ Z : List ci.chartRing, IsTransformedContactSystem D1 q1 Z → D1.invariantList q1 Z = (List.ofFn ci.invariant).take Z.length
  | [], _ => by simp [DerivationDatum.invariantList]
  | z :: Z, ⟨hG, hZ, ha, _⟩ => by
    rw [DerivationDatum.invariantList, invariantList_of_isTransformedContactSystem Z hG, ha, List.length_cons, List.take_succ]
    simp [List.getElem?_ofFn, hZ, untopOrZero]

lemma get_of_isTransformedContactSystem : ∀ Z : List ci.chartRing, IsTransformedContactSystem D1 q1 Z → ∀ i : Fin Z.length,
    ∃ m : Fin ci.numContacts, m.val < Z.length ∧ D1.stageInvariant q1 (Z.drop i) = ((ci.invariant m : ℚ) : WithTop ℚ) ∧
      ∃ u : ci.chartRing, u ∉ q1 ∧ ((Z.get i : ci.chartRing) : ci.AdjoinRadicalAway) = (u : ci.AdjoinRadicalAway) * ci.chartContact m
  | [], _, i => i.elim0
  | z :: Z, ⟨hG, hZ, ha, u, hu, hz⟩, ⟨0, _⟩ =>
    ⟨⟨Z.length, hZ⟩, by simp, by show D1.stageInvariant q1 (z :: Z) = _; exact ha, u, hu, by simpa using hz⟩
  | z :: Z, ⟨hG, _, _, _⟩, ⟨i + 1, hi⟩ => by
    obtain ⟨m, hm, ha, u, hu, hz⟩ := get_of_isTransformedContactSystem Z hG ⟨i, by simpa using hi⟩
    exact ⟨m, by simp; omega, by simpa using ha, u, hu, by simpa using hz⟩

lemma mem_contactsUpTo {j : ℕ} (m : Fin ci.numContacts) (hm : m.val < j) : ci.contact m ∈ ContactStages.contactsUpTo ci j := by
  unfold ContactStages.contactsUpTo
  rw [List.mem_reverse, List.mem_iff_getElem]
  refine ⟨m.val, by simp; omega, ?_⟩
  simp

lemma recipWithTop_nonneg {a : WithTop ℚ} (ha : 0 < a) : 0 ≤ recipWithTop a := by
  cases a with
  | top => simp [recipWithTop]
  | coe b =>
    have : (0 : ℚ) < b := by exact_mod_cast ha
    simp only [recipWithTop]; positivity

lemma get_mem_G_drop (Z : List ci.chartRing) (Y : Fin Z.length → Fin D1.rank → ci.chartRing) (u0 : ci.chartRing)
    (hYz : ∀ l i, D1.action (Y l) (Z.get i) = if l = i then u0 else 0) (i : Fin Z.length) :
    Y i ∈ D1.fieldsVanishingOn (Z.drop (i.val + 1)) := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_drop]
  have e := hYz i ⟨i.val + 1 + m, by simp at hm; omega⟩
  simp only [List.get_eq_getElem] at e
  rw [e, if_neg]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

variable [hq1 : q1.IsPrime]

lemma get_mem_Cof (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (hD1 : D1.IsLieDatum) (hR1 : D1.ideal ≤ q1)
    (Z : List ci.chartRing) (hZc : D1.IsContactSystem q1 Z) (a : WithTop ℚ) (hapos : 0 < a) (i : Fin Z.length) :
    Z.get i ∈ D1.stageCoeffRees q1 Z a (recipWithTop (D1.stageInvariant q1 (Z.drop i))) := by
  have hd : Z.drop i = Z.get i :: Z.drop (i.val + 1) := by
    rw [List.drop_eq_getElem_cons i.2, List.get_eq_getElem]
  have hc := ContactStages.C_drop_le q1 h1a h1b D1 hD1 hq1 hR1 Z i hZc
  have hc2 := (h1a D1 q1 hD1 hq1 hR1 Z hZc a hapos).1.2.1
  apply hc2
  apply hc
  have hcd := ContactLists.isContactSystem_drop D1 q1 Z i hZc
  rw [hd] at hcd ⊢
  exact hcd.2.2.1

theorem act_transform_near_of_mem_G (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (hb4 : AnyUniverse.FreeBasisAdaptedToContacts.{u}) (hD1 : D1.IsLieDatum) (hR1 : D1.ideal ≤ q1)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hH1s : ∀ η ∈ ci.chartFields, ∃ m ∈ ci.chartRing, ci.actionLocal Dt η ci.radical = ci.radical * m)
    (Z : List ci.chartRing) (hZc : D1.IsContactSystem q1 Z) (hG : IsTransformedContactSystem D1 q1 Z)
    (a : WithTop ℚ) (hapos : 0 < a) (haZ : D1.stageInvariant q1 Z ≤ a) (k : ℕ)
    (θ : Fin Δ.rank → M) (hθ : θ ∈ Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci Z.length)) (hT : TransformFormula.scaledField Δ k θ ci ∈ ci.chartFields) :
    ∀ (y : M) (e : ℚ) (n : ℤ), TransformNear.MemNear ci q1 (D1.stageCoeffRees q1 Z a e) (chartTransform ci y n) →
      TransformNear.MemNear ci q1 (D1.stageCoeffRees q1 Z a (e - recipWithTop a)) (chartTransform ci (Δ.action θ y) (n - k)) := by
  set T := TransformFormula.scaledField Δ k θ ci with hTdef
  obtain ⟨mL, hmL, hsm⟩ := hH1s T hT
  have hl : ci.actionLocal Dt T ci.radical * ci.radicalInv ∈ ci.chartRing := by
    rw [hsm, mul_right_comm, BlowupChartTransforms.radical_mul_radicalInv, one_mul]; exact hmL
  obtain ⟨u0, hu0, Y, -, hYz, -⟩ := hb4 D1 q1 hD1 hq1 hR1 Z hZc
  obtain ⟨ηT, hηT⟩ := exists_act_eq_actionLocal_of_mem_chartFields (Dt := Dt) D1 h hDD hT
  have hι := recipWithTop_nonneg hapos
  have hA := h1a D1 q1 hD1 hq1 hR1 Z hZc a hapos

  have hdeg := hasDegNear_scaledField (q1 := q1) D1 h hDD (D1.coeffGens (D1.fieldsVanishingOn Z) (D1.stageGens q1 Z) (recipWithTop a)) (recipWithTop a) hι
    (fun i => Z.get i) Y u0 hu0 hYz
    (fun η hη => hA.1.2.2.1 η (fun x hx => by
      obtain ⟨i, rfl⟩ := List.get_of_mem hx; exact hη i))
    (fun i => recipWithTop (D1.stageInvariant q1 (Z.drop i)))
    (fun i => hA.2.2 haZ i i.2 (Y i) (get_mem_G_drop D1 Z Y u0 hYz i))
    hT (fun i => by
      obtain ⟨m, hm, ham, u, hu, hz⟩ := get_of_isTransformedContactSystem D1 q1 Z hG i
      have hzC := get_mem_Cof D1 q1 h1a h1b hD1 hR1 Z hZc a hapos i
      have hxNL : TransformNear.MemNear ci q1 (D1.stageCoeffRees q1 Z a (recipWithTop (D1.stageInvariant q1 (Z.drop i)))) (ci.chartContact m) :=
        ⟨u, hu, Z.get i, hzC, hz⟩

      have hs := TransformFormula.actionLocal_scaledField_transform Δ ci Dt hext k θ (ci.contact m) (ci.scaledWeight m)
      rw [hθ (ci.contact m) (mem_contactsUpTo m hm), _root_.map_zero, zero_mul, zero_sub] at hs
      have hx'eq : ci.chartContact m = ci.toAdjoinRadicalAway (ci.contact m) * ci.radicalZpow (-(ci.scaledWeight m : ℤ)) := rfl
      obtain ⟨ηu, hηu⟩ : ∃ c : ci.chartRing, (c : ci.AdjoinRadicalAway) = ci.actionLocal Dt T (u : ci.AdjoinRadicalAway) := ⟨D1.action ηT u, hηT u⟩
      set L : ci.chartRing := ⟨_, hl⟩
      have key : ci.actionLocal Dt T ((Z.get i : ci.chartRing) : ci.AdjoinRadicalAway) =
          ((-( (ci.scaledWeight m : ci.chartRing)) * L * u + ηu : ci.chartRing) : ci.AdjoinRadicalAway) * ci.chartContact m := by
        rw [hz, TransformFormula.actionLocal_mul, ← hηu, hx'eq, hs]
        simp only [L]
        push_cast
        ring
      rw [key]
      exact TransformNear.memNear_mul_left _ hxNL)
  exact memNear_chartTransform_act D1 hext h hDD (D1.coeffGens (D1.fieldsVanishingOn Z) (D1.stageGens q1 Z) (recipWithTop a)) (recipWithTop a) hι k θ hT hl hdeg

end InvariantDrop

end Foliation.AllRanks.Resolution

end
