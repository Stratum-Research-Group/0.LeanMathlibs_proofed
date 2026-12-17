import Foliation.AllRanks.Global.Stages.TrivialInvariantCore
import Foliation.AllRanks.Global.Stages.StageDatumInvariant
namespace Foliation.AllRanks.Resolution.DerivationDatum end Foliation.AllRanks.Resolution.DerivationDatum

noncomputable section

universe u v

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

section Gen

variable {M : Type*} [CommRing M] (Δ : DerivationDatum M)

lemma isContactSystem_of_append (q : Ideal M) : ∀ zs ys : List M, Δ.IsContactSystem q (zs ++ ys) → Δ.IsContactSystem q ys
  | [], _, h => h
  | _ :: zs, ys, h => isContactSystem_of_append q zs ys h.1

lemma exists_invariantList_append_eq (q : Ideal M) : ∀ zs ys : List M, ∃ t, Δ.invariantList q (zs ++ ys) = Δ.invariantList q ys ++ t
  | [], ys => ⟨[], by simp⟩
  | _ :: zs, ys => by
    obtain ⟨t, ht⟩ := exists_invariantList_append_eq q zs ys
    exact ⟨t ++ [untopOrZero (Δ.nextStageInvariant q (zs ++ ys))], by simp [DerivationDatum.invariantList, ht]⟩

lemma _root_.Foliation.AllRanks.Resolution.DerivationDatum.S_nil_eq (q : Ideal M) : Δ.stageGens q [] = {p | p.1 ∈ Δ.ideal ∧ p.2 = 1} := rfl

lemma _root_.Foliation.AllRanks.Resolution.DerivationDatum.coeffGens_S_nil (q q' : Ideal M) (G : Set (Fin Δ.rank → M)) : Δ.coeffGens G (Δ.stageGens q []) 1 = Δ.stageGens q' [] := by
  ext p
  constructor
  · rintro ⟨g, b, m, ⟨hg, hb⟩, hw, hp2, hpos⟩
    simp only at hb
    subst hb
    have hm : m = 0 := by
      rw [hp2] at hpos
      have : (m : ℚ) < 1 := by linarith
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    subst hm
    simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hw
    refine ⟨hw ▸ hg, ?_⟩
    rw [hp2]; simp
  · rintro ⟨hg, hp⟩
    exact ⟨p.1, 1, 0, ⟨hg, rfl⟩, by simp [DerivationDatum.iteratedActions], by rw [hp]; simp, by rw [hp]; norm_num⟩

lemma isContactSystem_of_le_of_mem_R (q P : Ideal M) (hRP : Δ.ideal ≤ P) (hPq : P ≤ q) :
    ∀ ys : List M, Δ.IsContactSystem q ys → (∀ y ∈ ys, y ∈ Δ.ideal) →
      Δ.IsContactSystem P ys ∧ Δ.stageGens P ys = Δ.stageGens P [] ∧ ∀ c ∈ Δ.invariantList P ys, c = 1
  | [], _, _ => ⟨trivial, rfl, by simp [DerivationDatum.invariantList]⟩
  | y :: ys, hc, hR => by
    obtain ⟨hcP, hS, h1⟩ := isContactSystem_of_le_of_mem_R q P hRP hPq ys hc.1 (fun z hz => hR z (List.mem_cons_of_mem _ hz))
    obtain ⟨-, -, -, θ, hθ, hθy⟩ := hc
    have hyR : y ∈ Δ.ideal := hR y (List.mem_cons_self ..)
    have hleast : IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn ys) (Δ.stageGens P []) P) 1 := by
      constructor
      · refine ⟨y, 1, 1, ⟨hyR, rfl⟩, ⟨Δ.action θ y, ⟨θ, hθ, y, by simp [DerivationDatum.iteratedActions], rfl⟩, fun h => hθy (hPq h)⟩, by norm_num⟩
      · rintro ρ' ⟨g, b, m, ⟨hg, hb⟩, ⟨z, hz, hzP⟩, rfl⟩
        simp only at hb
        subst hb
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hz
          exact absurd (hRP (hz ▸ hg)) hzP
        · simp only [div_one]; exact_mod_cast hm
    have haN : Δ.nextStageInvariant P ys = 1 := by
      show Δ.nextInvariant (Δ.fieldsVanishingOn ys) (Δ.stageGens P ys) P = 1
      rw [hS]
      unfold DerivationDatum.nextInvariant
      rw [dif_pos ⟨1, hleast⟩]
      have := (Classical.choose_spec (⟨1, hleast⟩ : ∃ ρ, IsLeast (Δ.orderRatios (Δ.fieldsVanishingOn ys) (Δ.stageGens P []) P) ρ)).unique hleast
      rw [this]; rfl
    have hr1 : recipWithTop (1 : WithTop ℚ) = 1 := by
      show recipWithTop ((1 : ℚ) : WithTop ℚ) = 1
      simp [recipWithTop]
    refine ⟨⟨hcP, by rw [haN]; exact WithTop.one_ne_top, ?_, θ, hθ, fun h => hθy (hPq h)⟩, ?_, ?_⟩
    · rw [haN, hr1]; exact R_mem_Cof Δ P ys 1 y hyR
    · show Δ.coeffGens (Δ.fieldsVanishingOn ys) (Δ.stageGens P ys) (recipWithTop (Δ.nextStageInvariant P ys)) = Δ.stageGens P []
      rw [haN, hr1, hS]; exact DerivationDatum.coeffGens_S_nil Δ P P _
    · intro c hc'
      simp only [DerivationDatum.invariantList, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · exact h1 c hc'
      · rw [haN]; rfl

end Gen

theorem exists_contacts_near_finished_point {E : Type u} [Field E] {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A) (b : Fin n → B) (jB : B →+* E)
    (hP : IsLogDerivationPair δ cT pi b) (hj : Function.Injective jB)
    (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (hA : IsPresentationAction δ D0)
    (D : StageDatum E A n) (hS : D.IsStage D0 pi b jB) (q : Ideal D.M) (hq : q.IsPrime)
    (hPq : RingHom.ker D.π ≤ q) (hfin : IsFinishedValue n (D.Δ.invariantAt q)) :
    ∃ (x : Fin n → D.M) (Y : Fin n → Fin D.Δ.rank → D.M) (u : D.M), u ∉ q ∧ (∀ i, x i ∈ D.Δ.ideal) ∧
      (∀ i i', D.Δ.action (Y i) (x i') = if i = i' then u else 0) ∧
      ∀ η : Fin D.Δ.rank → D.M, (∀ i, D.Δ.action η (x i) = 0) → ∀ f ∈ RingHom.ker D.π, D.Δ.action η f ∈ RingHom.ker D.π := by
  classical
  have hD : D.Δ.IsLieDatum := hS.1
  have hR : D.Δ.ideal ≤ RingHom.ker D.π := hS.2.2.2.2.2.2.1
  have hRq : D.Δ.ideal ≤ q := hR.trans hPq
  have hPr : (RingHom.ker D.π).IsPrime := RingHom.ker_isPrime _
  have hRD1 : AnyUniverse.ContactsLeRankAndRunExists.{v} := AnyUniverse.contactsLeRankAndRunExists
  have hRL1c : AnyUniverse.StageAlgebraEqInitialOfOrdersEqOne.{v} := AnyUniverse.stageAlgebraEqInitialOfOrdersEqOne
  have hRL2 : AnyUniverse.InvariantIndependentOfContacts.{v} := AnyUniverse.invariantIndependentOfContacts
  obtain ⟨-, xs, hrun, -⟩ := hRD1 D.Δ q hD hq hRq
  have hinv : D.Δ.invariantAt q = D.Δ.invariantList q xs := ((hRL2 D.Δ q hD hq hRq).2 xs hrun).1
  rw [hinv] at hfin
  have hlen_ge : n ≤ xs.length := by
    have := hfin.length_le
    rwa [List.length_replicate, invariantList_length] at this
  set zs := xs.take (xs.length - n)
  set ys := xs.drop (xs.length - n)
  have hxs : xs = zs ++ ys := (List.take_append_drop _ _).symm
  have hlen : ys.length = n := by simp [ys]; omega
  have hcq : D.Δ.IsContactSystem q ys := isContactSystem_of_append D.Δ q zs ys (hxs ▸ hrun.1)
  obtain ⟨t, ht⟩ := exists_invariantList_append_eq D.Δ q zs ys
  have hpre : D.Δ.invariantList q ys <+: D.Δ.invariantList q xs := by rw [hxs, ht]; exact List.prefix_append _ _
  have hones : ∀ c ∈ D.Δ.invariantList q ys, c = 1 := by
    have e1 := List.prefix_iff_eq_take.1 hpre
    have e2 := List.prefix_iff_eq_take.1 hfin
    rw [invariantList_length, hlen] at e1
    rw [List.length_replicate] at e2
    rw [e1, ← e2]
    intro c hc; exact List.eq_of_mem_replicate hc

  have key : ∀ zs' : List D.M, D.Δ.IsContactSystem q zs' → (∀ c ∈ D.Δ.invariantList q zs', c = 1) → ∀ x ∈ zs', x ∈ D.Δ.ideal := by
    intro zs'
    induction zs' with
    | nil => intro _ _ x hx; simp at hx
    | cons y ys' ih =>
      intro hc h1 x hx
      obtain ⟨hcys, hne, hymem, -⟩ := id hc
      have h1' : ∀ c ∈ D.Δ.invariantList q ys', c = 1 := fun c hc' => h1 c (by
        simp only [DerivationDatum.invariantList]; exact List.mem_append_left _ hc')
      rcases List.mem_cons.mp hx with rfl | hx
      · have hfin' : untopOrZero (D.Δ.nextStageInvariant q ys') = 1 := h1 _ (by simp [DerivationDatum.invariantList])
        have haN : D.Δ.nextStageInvariant q ys' = 1 := by
          revert hfin' hne
          cases D.Δ.nextStageInvariant q ys' with
          | top => intro h; exact absurd rfl h
          | coe a => intro _ h; simp [untopOrZero] at h; rw [h]; rfl
        have hmem : x ∈ D.Δ.stageRees q (x :: ys') 1 := by
          have e : D.Δ.stageRees q (x :: ys') = D.Δ.stageCoeffRees q ys' (D.Δ.nextStageInvariant q ys') := rfl
          have hr1 : recipWithTop (1 : WithTop ℚ) = 1 := by
            show recipWithTop ((1 : ℚ) : WithTop ℚ) = 1
            simp [recipWithTop]
          have hymem' := hymem
          rw [haN, hr1] at hymem'
          rw [e, haN]
          exact hymem'
        rw [hRL1c D.Δ q hD hq hRq (x :: ys') hc h1 1] at hmem
        exact C_nil_le_R D.Δ q hmem
      · exact ih hcys h1' x hx
  have hysR : ∀ y ∈ ys, y ∈ D.Δ.ideal := key ys hcq hones

  obtain ⟨hcP, -, -⟩ := isContactSystem_of_le_of_mem_R D.Δ q (RingHom.ker D.π) hR hPq ys hcq hysR
  obtain ⟨-, xs0, hrun0, -⟩ := hRD1 D.Δ (RingHom.ker D.π) hD hPr hR
  have hinv0 := ((hRL2 D.Δ (RingHom.ker D.π) hD hPr hR).2 xs0 hrun0).1
  rw [stageInvAllOnes.{u, v} δ cT pi b jB hP hj D0 hA D hS] at hinv0
  have hlen0 : xs0.length = n := by
    rw [← invariantList_length D.Δ _ xs0, ← hinv0, List.length_replicate]
  have haN := ((hRL2 D.Δ (RingHom.ker D.π) hD hPr hR).1 ys xs0 hcP hrun0.1 (by rw [hlen, hlen0])).2.2.1
  have hrunP : D.Δ.IsCompleteContactSystem (RingHom.ker D.π) ys := ⟨hcP, haN.trans hrun0.2⟩
  have hcore := (finishedFieldsPreserveKernel_of_stageInvAllOnes stageInvAllOnes.{u, v}) δ cT pi b jB hP hj D0 hA D hS ys hrunP
  obtain ⟨-, u, hu, Y, hY⟩ := (hRD1 D.Δ q hD hq hRq).1 ys hcq
  refine ⟨fun i => ys.get (Fin.cast hlen.symm i), fun i => Y (Fin.cast hlen.symm i), u, hu,
    fun i => hysR _ (List.get_mem _ _), ?_, ?_⟩
  · intro i i'
    rw [hY]
    simp [Fin.cast_inj]
  · intro η hη f hf
    refine hcore.2.2 η ?_ f hf
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hy
    have := hη (Fin.cast hlen j)
    simpa using this

end Foliation.AllRanks.Global.Stages
