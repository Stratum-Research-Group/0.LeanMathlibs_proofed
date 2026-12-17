import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import Foliation.EquivariantResolution.DerivationSheafStatement
import Foliation.EquivariantResolution.DerivationLiftLocalIsoStatement
import Foliation.EquivariantResolution.BlowupLiftStatements
import Foliation.EquivariantResolution.MarkedPreservation
import Foliation.EquivariantResolution.LocalIsomorphism
import ResolutionCharZero.Blowup.Sequence

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem isLift_congr_der'' {k : Type u} [Field k] {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {q₁ q₂ : Y ⟶ Spec (CommRingCat.of k)} {π : Y ⟶ X} {θ : SchemeDerivation k X p}
    {θ₁ : SchemeDerivation k Y q₁} {θ₂ : SchemeDerivation k Y q₂} (h : θ₁.der = θ₂.der)
    (h₁ : θ₁.IsLift π θ) : θ₂.IsLift π θ := by
  intro U V hV a
  rw [← h]
  exact h₁ U V hV a

theorem preserves_congr_der''' {k : Type u} [Field k] {Y : Scheme.{u}}
    {q₁ q₂ : Y ⟶ Spec (CommRingCat.of k)} {θ₁ : SchemeDerivation k Y q₁} {θ₂ : SchemeDerivation k Y q₂}
    (h : θ₁.der = θ₂.der) (I : Y.IdealSheafData) (h₁ : θ₁.Preserves I) : θ₂.Preserves I := by
  intro U a ha
  rw [← h]
  exact h₁ U a ha

theorem isLocalIso_surjective_of_isStrictPullbackSeq {X X' : Scheme.{u}} (h : X' ⟶ X)
    (hsurj : Function.Surjective h.base) (hloc : IsLocalIso h) (s : BlowupSeq X) (s' : BlowupSeq X')
    (σ : ∀ i : ℕ, i ≤ s'.length → (s'.obj i ⟶ s.obj i))
    (hσ0 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = s'.isoZero.hom ≫ h)
    (hσpb : ∀ i : ℕ, ∀ hi : i < s'.length,
      IsPullback (σ (i + 1) hi) (s'.blowupMap i) (s.blowupMap i) (σ i hi.le)) :
    ∀ i (hi : i ≤ s'.length), IsLocalIso (σ i hi) ∧ Function.Surjective (σ i hi).base := by
  intro i
  induction i with
  | zero =>
    intro hi
    have e : σ 0 hi = (s'.isoZero.hom ≫ h) ≫ s.isoZero.inv := (Iso.eq_comp_inv _).mpr hσ0
    have : Surjective h := ⟨hsurj⟩
    have hs : Surjective (σ 0 hi) := by rw [e]; infer_instance
    refine ⟨?_, hs.surj⟩
    rw [e]
    exact isLocalIso_comp_openImmersion (isLocalIso_openImmersion_comp s'.isoZero.hom hloc) s.isoZero.inv
  | succ i ih =>
    intro hi
    obtain ⟨hl, hs⟩ := ih (Nat.le_of_succ_le hi)
    have hpb := hσpb i hi
    refine ⟨isLocalIso_of_isPullback hpb hl, ?_⟩
    have : Surjective (σ i (Nat.le_of_succ_le hi)) := ⟨hs⟩
    have h2 : Surjective (σ (i + 1) hi) :=
      MorphismProperty.of_isPullback (P := @Surjective) hpb.flip this
    exact h2.surj

theorem structMap_of_isStrictPullbackSeq {X X' : Scheme.{u}} (h : X' ⟶ X) (s : BlowupSeq X)
    (s' : BlowupSeq X') (σ : ∀ i : ℕ, i ≤ s'.length → (s'.obj i ⟶ s.obj i))
    (hσ0 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = s'.isoZero.hom ≫ h)
    (hσpb : ∀ i : ℕ, ∀ hi : i < s'.length,
      IsPullback (σ (i + 1) hi) (s'.blowupMap i) (s.blowupMap i) (σ i hi.le)) :
    ∀ i (hi : i ≤ s'.length), σ i hi ≫ s.structMap i = s'.structMap i ≫ h := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [s.structMap_zero, s'.structMap_zero]
    exact hσ0
  | succ i ih =>
    intro hi
    rw [s.structMap_succ, s'.structMap_succ, ← Category.assoc, (hσpb i hi).w, Category.assoc,
      ih (Nat.le_of_succ_le hi), Category.assoc]

theorem liftsAlongStrictPullbackSeqIff_of_existsUniqueLiftAlongBlowup_and_localIso (hL : ExistsUniqueLiftLocalIso.{u}) (hP : PreservesIffComapOfSurjectiveLocalIso.{u}) (hB : ExistsUniqueLiftAlongBlowup.{u})
    (hC : DerivationLiftComp.{u}) (hO : ExistsUniqueLiftOpenImmersion.{u}) : LiftsAlongStrictPullbackSeqIff.{u} := by
  intro k _ X X' p h hsurj hloc s s' hs θ θ' hθ'
  obtain ⟨hlen, σ, hσ0, hσpb, hσc⟩ := hs
  have F1 := isLocalIso_surjective_of_isStrictPullbackSeq h hsurj hloc s s' σ hσ0 hσpb
  have F2 := structMap_of_isStrictPullbackSeq h s s' σ hσ0 hσpb
  have F2' : ∀ i (hi : i ≤ s'.length),
      s'.structMap i ≫ h ≫ p = σ i hi ≫ s.structMap i ≫ p := by
    intro i hi
    rw [← Category.assoc, ← F2 i hi, Category.assoc]
  constructor
  ·
    rintro ⟨θs, h0, hst⟩
    have hex : ∀ i, ∃ θi : SchemeDerivation k (s'.obj i) (s'.structMap i ≫ h ≫ p),
        ∀ hi : i ≤ s'.length, θi.IsLift (σ i hi) (θs i) := by
      intro i
      by_cases hi : i ≤ s'.length
      · obtain ⟨lam, hlam, -⟩ := hL k _ _ (s.structMap i ≫ p) (σ i hi) (F1 i hi).1 (θs i)
        exact ⟨withStructMap (F2' i hi) lam, fun _ => hlam⟩
      · exact ⟨SchemeDerivation.zero k _ _, fun h' => absurd h' hi⟩
    choose θ's hθ's using hex
    refine ⟨θ's, ?_, fun i hi => ?_⟩
    · have hc := hC k _ _ _ _ _ _ s.isoZero.hom (σ 0 (Nat.zero_le _)) θ (θs 0) (θ's 0) h0
        (hθ's 0 (Nat.zero_le _))
      rw [hσ0] at hc
      exact isLift_cancel_of_isLocalIso s'.isoZero.hom h hloc θ θ' (θ's 0) hθ' hc
    · have hi' : i < s.length := hlen ▸ hi
      obtain ⟨hpres, hlift⟩ := hst i hi'
      refine ⟨?_, ?_⟩
      · rw [hσc i hi]
        exact (hP k _ _ _ _ (σ i hi.le) (F1 i hi.le).2 (F1 i hi.le).1 (θs i) (θ's i) (hθ's i hi.le)
          (s.center i)).mp hpres
      · have hc := hC k _ _ _ _ _ _ (s.blowupMap i) (σ (i + 1) hi) (θs i) (θs (i + 1)) (θ's (i + 1)) hlift
          (hθ's (i + 1) hi)
        rw [(hσpb i hi).w] at hc
        exact isLift_cancel_of_isLocalIso (s'.blowupMap i) (σ i hi.le) (F1 i hi.le).1 (θs i) (θ's i) (θ's (i + 1))
          (hθ's i hi.le) hc
  ·
    rintro ⟨θ's, h0', hst'⟩
    let Q : ℕ → Prop := fun n => ∃ θs : ∀ i : ℕ, SchemeDerivation k (s.obj i) (s.structMap i ≫ p),
      (θs 0).IsLift s.isoZero.hom θ ∧
      (∀ i, i < n → (θs i).Preserves (s.center i) ∧ (θs (i + 1)).IsLift (s.blowupMap i) (θs i)) ∧
      (∀ i, i ≤ n → ∀ hiL : i ≤ s'.length, (θ's i).IsLift (σ i hiL) (θs i))
    have hQ : ∀ n, n ≤ s'.length → Q n := by
      intro n
      induction n with
      | zero =>
        intro _
        obtain ⟨lam0, hlam0, -⟩ := hO k X (s.obj 0) p s.isoZero.hom θ
        have e0 : s.structMap 0 ≫ p = s.isoZero.hom ≫ p := by rw [s.structMap_zero]
        let θ0 := withStructMap e0 lam0
        have hθ0 : θ0.IsLift s.isoZero.hom θ := hlam0
        refine ⟨Function.update (fun i => SchemeDerivation.zero k (s.obj i) (s.structMap i ≫ p)) 0 θ0,
          ?_, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi _ => ?_⟩
        · rw [Function.update_self]
          exact hθ0
        · obtain rfl : i = 0 := Nat.le_zero.mp hi
          rw [Function.update_self]
          have hc := hC k _ _ _ _ _ _ h s'.isoZero.hom θ θ' (θ's 0) hθ' h0'
          rw [← hσ0] at hc
          exact isLift_cancel_of_isLocalIso (σ 0 (Nat.zero_le _)) s.isoZero.hom
            (isLocalIso_of_isOpenImmersion s.isoZero.hom) θ θ0 (θ's 0) hθ0 hc
      | succ n ih =>
        intro hn
        have hnL : n < s'.length := hn
        have hnL' : n < s.length := hlen ▸ hnL
        obtain ⟨θs, h0, hst, hσl⟩ := ih (Nat.le_of_succ_le hn)
        have hσn : (θ's n).IsLift (σ n hnL.le) (θs n) := hσl n le_rfl hnL.le
        obtain ⟨hpres', hlift'⟩ := hst' n (hlen ▸ hnL)
        have hpres : (θs n).Preserves (s.center n) := by
          refine (hP k _ _ _ _ (σ n hnL.le) (F1 n hnL.le).2 (F1 n hnL.le).1 (θs n) (θ's n) hσn
            (s.center n)).mpr ?_
          rw [← hσc n hnL]
          exact hpres'
        obtain ⟨ν, hν, -⟩ := hB k _ _ (s.structMap n ≫ p) (s.blowupMap n) (s.center n)
          (s.isBlowup n hnL') (θs n) hpres
        have e1 : s.structMap (n + 1) ≫ p = s.blowupMap n ≫ s.structMap n ≫ p := by
          rw [s.structMap_succ, Category.assoc]
        let new := withStructMap e1 ν
        have hnew : new.IsLift (s.blowupMap n) (θs n) := hν

        have hlast : (θ's (n + 1)).IsLift (σ (n + 1) hn) new := by
          obtain ⟨lam, hlam, -⟩ := hL k _ _ (s.structMap (n + 1) ≫ p) (σ (n + 1) hn) (F1 (n + 1) hn).1 new
          have hc := hC k _ _ _ _ _ _ (s.blowupMap n) (σ (n + 1) hn) (θs n) new lam hnew hlam
          rw [(hσpb n hnL).w] at hc
          have hlam' := isLift_cancel_of_isLocalIso (s'.blowupMap n) (σ n hnL.le) (F1 n hnL.le).1 (θs n) (θ's n) lam hσn hc
          have hpresn : (θ's n).Preserves (s'.center n) := hpres'
          obtain ⟨_, -, huniq⟩ := hB k _ _ (s'.structMap n ≫ h ≫ p) (s'.blowupMap n) (s'.center n)
            (s'.isBlowup n hnL) (θ's n) hpresn
          have ea : s'.blowupMap n ≫ s'.structMap n ≫ h ≫ p = σ (n + 1) hn ≫ s.structMap (n + 1) ≫ p := by
            rw [← F2' (n + 1) hn, s'.structMap_succ, Category.assoc]
          have eb : s'.blowupMap n ≫ s'.structMap n ≫ h ≫ p = s'.structMap (n + 1) ≫ h ≫ p := by
            rw [s'.structMap_succ, Category.assoc]
          have hA := huniq (withStructMap ea lam) hlam'
          have hB' := huniq (withStructMap eb (θ's (n + 1))) (hlift')
          have hder : lam.der = (θ's (n + 1)).der := by
            have := congrArg SchemeDerivation.der (hA.trans hB'.symm)
            exact this
          exact isLift_congr_der'' hder hlam
        refine ⟨Function.update θs (n + 1) new, ?_, fun i hi => ?_, fun i hi hiL => ?_⟩
        · rw [Function.update_of_ne (Nat.succ_ne_zero n).symm]
          exact h0
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hst i hi
          · rw [Function.update_of_ne (by omega), Function.update_self]
            exact ⟨hpres, hnew⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hi | rfl
          · rw [Function.update_of_ne (by omega)]
            exact hσl i (by omega) hiL
          · rw [Function.update_self]
            exact hlast
    obtain ⟨θs, h0, hst, -⟩ := hQ s'.length le_rfl
    exact ⟨θs, h0, fun i hi => hst i (hlen ▸ hi)⟩

end Foliation.EquivariantResolution
