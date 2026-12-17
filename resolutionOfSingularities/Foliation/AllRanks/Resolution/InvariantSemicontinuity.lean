import Foliation.AllRanks.Resolution.InvariantOrderWellFounded
import Foliation.AllRanks.Resolution.RunExistenceAndFreeBasis
import Foliation.AllRanks.Resolution.StabilityOfStagesNearPrime
import Foliation.AllRanks.Resolution.StagesIndependentOfContacts

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.Semicontinuity

open Resolution InvariantOrder

variable {M : Type u} [CommRing M] (Δ : DerivationDatum M)

def StagesAgree (P q : Ideal M) (zs : List M) : Prop :=
  Δ.IsContactSystem P zs ∧ Δ.stageGens P zs = Δ.stageGens q zs ∧ Δ.invariantList P zs = Δ.invariantList q zs

lemma s_cons (q : Ideal M) (x : M) (xs : List M) :
    Δ.stageGens q (x :: xs) = Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)) := rfl

lemma one_not_mem_of_isPrime {q : Ideal M} (hq : q.IsPrime) : (1 : M) ∉ q :=
  fun h => hq.ne_top ((Ideal.eq_top_iff_one _).mpr h)

lemma exists_nbhd_nextStageInvariant_le (q : Ideal M) (hq : q.IsPrime) (xs : List M) :
    ∃ y ∉ q, ∀ P : Ideal M, y ∉ P → Δ.stageGens P xs = Δ.stageGens q xs → Δ.nextStageInvariant P xs ≤ Δ.nextStageInvariant q xs := by
  by_cases htop : Δ.nextStageInvariant q xs = ⊤
  · exact ⟨1, one_not_mem_of_isPrime hq, fun P _ _ => by rw [htop]; exact le_top⟩
  · obtain ⟨ρ, hρ, he⟩ := exists_isLeast_orderRatios_of_nextStageInvariant_ne_top Δ htop
    obtain ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, hρm⟩ := hρ.1
    refine ⟨y, hyq, fun P hyP hS => ?_⟩
    rw [he]
    apply nextStageInvariant_le_of_mem_orderRatios Δ P xs
    rw [hS]
    exact ⟨g, b, m, hgb, ⟨y, hy, hyP⟩, hρm⟩

lemma stagesAgree_cons {P q : Ideal M} {x : M} {xs : List M} (hA : StagesAgree Δ P q xs)
    (haN : Δ.nextStageInvariant P xs = Δ.nextStageInvariant q xs) (hc : Δ.IsContactSystem q (x :: xs))
    (hθ : ∃ θ ∈ Δ.fieldsVanishingOn xs, Δ.action θ x ∉ P) : StagesAgree Δ P q (x :: xs) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨_, hne, hx, _⟩ := hc
  have hCof : ∀ a, Δ.stageCoeffRees P xs a = Δ.stageCoeffRees q xs a := fun a => by
    show reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens P xs) (recipWithTop a)) = reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop a))
    rw [hA2]
  refine ⟨⟨hA1, by rw [haN]; exact hne, ?_, hθ⟩, ?_, ?_⟩
  · rw [hCof, haN]; exact hx
  · rw [s_cons, s_cons, hA2, haN]
  · rw [invariantList_cons, invariantList_cons, hA3, haN]

theorem exists_nbhd_stagesAgree_or_nextStageInvariant_lt (q : Ideal M) (hq : q.IsPrime) : ∀ xs : List M, Δ.IsContactSystem q xs →
    ∃ h ∉ q, ∀ P : Ideal M, h ∉ P → ∃ L zs, xs = L ++ zs ∧ StagesAgree Δ P q zs ∧
      ((L = [] ∧ Δ.nextStageInvariant P zs = Δ.nextStageInvariant q zs) ∨ Δ.nextStageInvariant P zs < Δ.nextStageInvariant q zs)
  | [], _ => by
    obtain ⟨y, hyq, hy⟩ := exists_nbhd_nextStageInvariant_le Δ q hq []
    refine ⟨y, hyq, fun P hyP => ⟨[], [], rfl, ⟨trivial, rfl, rfl⟩, ?_⟩⟩
    rcases (hy P hyP rfl).lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl ⟨rfl, h⟩
  | x :: xs, hc => by
    obtain ⟨h0, h0q, H0⟩ := exists_nbhd_stagesAgree_or_nextStageInvariant_lt q hq xs hc.1
    obtain ⟨θ, hθG, hθq⟩ := hc.2.2.2
    obtain ⟨y, hyq, hy⟩ := exists_nbhd_nextStageInvariant_le Δ q hq (x :: xs)
    refine ⟨h0 * Δ.action θ x * y, ?_, fun P hP' => ?_⟩
    · intro hm
      rcases hq.mem_or_mem hm with h1 | h1
      · rcases hq.mem_or_mem h1 with h2 | h2
        · exact h0q h2
        · exact hθq h2
      · exact hyq h1
    have h0P : h0 ∉ P := fun h => hP' (P.mul_mem_right _ (P.mul_mem_right _ h))
    have hθP : Δ.action θ x ∉ P := fun h => hP' (P.mul_mem_right _ (P.mul_mem_left _ h))
    have hyP : y ∉ P := fun h => hP' (P.mul_mem_left _ h)
    obtain ⟨L, zs, hxs, hA, hcase⟩ := H0 P h0P
    rcases hcase with ⟨hL, haN⟩ | hlt
    · have hz : zs = xs := by rw [hxs, hL, List.nil_append]
      rw [hz] at hA haN
      have hA' := stagesAgree_cons Δ hA haN hc ⟨θ, hθG, hθP⟩
      rcases (hy P hyP hA'.2.1).lt_or_eq with h | h
      · exact ⟨[], x :: xs, rfl, hA', Or.inr h⟩
      · exact ⟨[], x :: xs, rfl, hA', Or.inl ⟨rfl, h⟩⟩
    · exact ⟨x :: L, zs, by rw [hxs]; rfl, hA, Or.inr hlt⟩

lemma isContactSystem_of_append {q : Ideal M} : ∀ (L : List M) {zs : List M}, Δ.IsContactSystem q (L ++ zs) →
    Δ.IsContactSystem q zs ∧ (L ≠ [] → Δ.nextStageInvariant q zs ≠ ⊤)
  | [], _, h => ⟨h, fun h' => absurd rfl h'⟩
  | [x], zs, h => by
    have h' : Δ.IsContactSystem q (x :: zs) := h
    exact ⟨h'.1, fun _ => h'.2.1⟩
  | x :: y :: L, zs, h => by
    have h' : Δ.IsContactSystem q (x :: ((y :: L) ++ zs)) := h
    have ih := isContactSystem_of_append (y :: L) h'.1
    exact ⟨ih.1, fun _ => ih.2 (List.cons_ne_nil _ _)⟩

lemma isContactSystem_drop_and_nextStageInvariant_ne_top {q : Ideal M} (ws : List M) (k : ℕ) (h : Δ.IsContactSystem q ws) :
    Δ.IsContactSystem q (ws.drop k) ∧ (0 < k → k ≤ ws.length → Δ.nextStageInvariant q (ws.drop k) ≠ ⊤) := by
  have h' : Δ.IsContactSystem q (ws.take k ++ ws.drop k) := by rw [List.take_append_drop]; exact h
  refine ⟨(isContactSystem_of_append Δ _ h').1, fun hk hkl => (isContactSystem_of_append Δ _ h').2 ?_⟩
  intro he
  have := congrArg List.length he
  rw [List.length_take, List.length_nil] at this
  omega

lemma invariantList_append_of_ne_nil (q : Ideal M) : ∀ (L zs : List M), L ≠ [] →
    ∃ T, Δ.invariantList q (L ++ zs) = Δ.invariantList q zs ++ untopOrZero (Δ.nextStageInvariant q zs) :: T
  | [], _, h => absurd rfl h
  | [x], zs, _ => ⟨[], by show Δ.invariantList q (x :: zs) = _; rw [invariantList_cons]⟩
  | x :: y :: L, zs, _ => by
    obtain ⟨T, hT⟩ := invariantList_append_of_ne_nil q (y :: L) zs (List.cons_ne_nil _ _)
    refine ⟨T ++ [untopOrZero (Δ.nextStageInvariant q ((y :: L) ++ zs))], ?_⟩
    show Δ.invariantList q (x :: ((y :: L) ++ zs)) = _
    rw [invariantList_cons, hT]; simp

lemma inv_eq_invariantList_append_of_isContactSystem (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{u}) (hD : Δ.IsLieDatum) {P : Ideal M} (hP : P.IsPrime)
    (hR : Δ.ideal ≤ P) {zs : List M} (hz : Δ.IsContactSystem P zs) (hne : Δ.nextStageInvariant P zs ≠ ⊤) :
    ∃ T, Δ.invariantAt P = Δ.invariantList P zs ++ untopOrZero (Δ.nextStageInvariant P zs) :: T := by
  obtain ⟨-, ws, hws, -⟩ := ContactStages.contactsLeRankAndRunExists Δ P hD hP hR
  obtain ⟨hL2a, hL2b⟩ := hRL2 Δ P hD hP hR
  rw [(hL2b ws hws).1]
  rcases lt_trichotomy zs.length ws.length with hlt | heq | hgt
  · obtain ⟨hws', -⟩ := isContactSystem_drop_and_nextStageInvariant_ne_top Δ ws (ws.length - zs.length) hws.1
    have hlen : (ws.drop (ws.length - zs.length)).length = zs.length := by
      rw [List.length_drop]; omega
    obtain ⟨h1, -, h3, -⟩ := hL2a _ _ hws' hz hlen
    obtain ⟨T, hT⟩ := invariantList_append_of_ne_nil Δ P (ws.take (ws.length - zs.length))
      (ws.drop (ws.length - zs.length)) (by
        intro he
        have := congrArg List.length he
        rw [List.length_take, List.length_nil] at this
        omega)
    rw [List.take_append_drop] at hT
    rw [hT, h1, h3]
    exact ⟨T, rfl⟩
  · obtain ⟨-, -, h3, -⟩ := hL2a _ _ hws.1 hz heq.symm
    exact absurd (h3.symm.trans hws.2) hne
  · obtain ⟨hz', hz'ne⟩ := isContactSystem_drop_and_nextStageInvariant_ne_top Δ zs (zs.length - ws.length) hz
    have hlen : ws.length = (zs.drop (zs.length - ws.length)).length := by
      rw [List.length_drop]; omega
    obtain ⟨-, -, h3, -⟩ := hL2a _ _ hws.1 hz' hlen
    exact absurd (h3.symm.trans hws.2) (hz'ne (by omega) (by omega))

lemma c_le_c_append (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) :
    ∀ (L : List M) {zs : List M}, Δ.IsContactSystem q (L ++ zs) → ∀ e, Δ.stageRees q zs e ≤ Δ.stageRees q (L ++ zs) e
  | [], _, _, _ => le_rfl
  | x :: L, zs, h, e => by
    have h' : Δ.IsContactSystem q (x :: (L ++ zs)) := h
    refine le_trans (c_le_c_append hD q hq hR L h'.1 e) ?_
    have hb := (ContactStages.nextOrderAndContactExist Δ q hD hq hR (L ++ zs) h'.1).2.2.2.1
    have hpos : (0 : WithTop ℚ) < Δ.nextStageInvariant q (L ++ zs) :=
      lt_of_lt_of_le (by exact_mod_cast (one_pos : (0 : ℚ) < 1)) (le_trans (le_max_right _ _) hb)
    exact (StageStability.reesClosureIsLeastStable Δ q hD hq hR (L ++ zs) h'.1 _ hpos).1.2.1 e

lemma pow_mem_rees_mul (S : Set (M × ℚ)) {y : M} {d : ℚ} (hy : y ∈ reesOfGens S d) :
    ∀ n : ℕ, y ^ n ∈ reesOfGens S (n * d)
  | 0 => by simp only [pow_zero, Nat.cast_zero, zero_mul]; exact one_mem_rees S le_rfl
  | n + 1 => by
    rw [pow_succ]
    have := mul_mem_rees S (pow_mem_rees_mul S hy n) hy
    have e : ((n + 1 : ℕ) : ℚ) * d = n * d + d := by push_cast; ring
    rw [e]; exact this

lemma filtrationTrivialAt_rees_of_mem_not_mem (S : Set (M × ℚ)) {P : Ideal M} (hP : P.IsPrime) {y : M} {d : ℚ}
    (hy : y ∈ reesOfGens S d) (hd : 0 < d) (hyP : y ∉ P) : FiltrationTrivialAt P (reesOfGens S) := by
  intro e hle
  obtain ⟨n, hn⟩ := Archimedean.arch e hd
  rw [nsmul_eq_mul] at hn
  have : y ^ n ∈ reesOfGens S e := rees_le_rees_of_le S hn (pow_mem_rees_mul S hy n)
  exact hyP (hP.mem_of_pow_mem n (hle this))

theorem exists_nbhd_invariantLexLe_and_stages_of_isCompleteContactSystem (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{u}) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q)
    (xs : List M) (hrun : Δ.IsCompleteContactSystem q xs) :
    ∃ h ∉ q, ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P → h ∉ P →
      InvariantLexLe (Δ.invariantAt P) (Δ.invariantAt q) ∧
      (Δ.invariantAt P = Δ.invariantAt q → Δ.IsCompleteContactSystem P xs ∧ Δ.stageGens P xs = Δ.stageGens q xs ∧ FiltrationEqAt P (Δ.terminalRees q xs) (Δ.terminalReesAt P)) ∧
      (InvariantLexLt (Δ.invariantAt P) (Δ.invariantAt q) → FiltrationTrivialAt P (Δ.terminalRees q xs)) := by
  obtain ⟨h, hhq, H⟩ := exists_nbhd_stagesAgree_or_nextStageInvariant_lt Δ q hq xs hrun.1
  refine ⟨h, hhq, fun P hP hRP hhP => ?_⟩
  have hinvq := ((hRL2 Δ q hD hq hR).2 xs hrun).1
  obtain ⟨L, zs, hxs, hA, hcase⟩ := H P hhP
  rcases hcase with ⟨hL, haN⟩ | hlt
  · have hz : zs = xs := by rw [hxs, hL, List.nil_append]
    rw [hz] at hA haN
    have hrunP : Δ.IsCompleteContactSystem P xs := ⟨hA.1, haN.trans hrun.2⟩
    obtain ⟨hinvP, hJP⟩ := (hRL2 Δ P hD hP hRP).2 xs hrunP
    have hinv : Δ.invariantAt P = Δ.invariantAt q := by rw [hinvP, hinvq, hA.2.2]
    have hJ : Δ.terminalRees q xs = Δ.terminalRees P xs := by
      show reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop ⊤)) = reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens P xs) (recipWithTop ⊤))
      rw [hA.2.1]
    refine ⟨Or.inl hinv, fun _ => ⟨hrunP, hA.2.1, ?_⟩, fun hl => ?_⟩
    · rw [hJ]; exact ⟨hJP.2, hJP.1⟩
    · rw [hinv] at hl; exact absurd hl (invariantLexLt_irrefl _)
  · have hPne : Δ.nextStageInvariant P zs ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨T, hT⟩ := inv_eq_invariantList_append_of_isContactSystem Δ hRL2 hD hP hRP hA.1 hPne
    obtain ⟨ρ, hρ, heρ⟩ := exists_isLeast_orderRatios_of_nextStageInvariant_ne_top Δ hPne
    obtain ⟨g, b, m, hgb, ⟨y, hyw, hyP⟩, hρm⟩ := hρ.1
    rw [hA.2.1] at hgb
    have hb : 0 < b := positiveDegreeGens_s Δ q zs _ hgb
    have hρ0 : 0 ≤ ρ := by rw [hρm]; positivity
    have hρlt : (ρ : WithTop ℚ) < Δ.nextStageInvariant q zs := by rw [← heρ]; exact hlt
    have htop0 : (0 : WithTop ℚ) < ⊤ := WithTop.coe_lt_top (0 : ℚ)
    suffices key : InvariantLexLt (Δ.invariantAt P) (Δ.invariantAt q) ∧ ∃ d, 0 < d ∧ y ∈ Δ.terminalRees q xs d by
      obtain ⟨hlt', d, hd, hy⟩ := key
      refine ⟨Or.inr hlt', fun he => ?_, fun _ => filtrationTrivialAt_rees_of_mem_not_mem _ hP hy hd hyP⟩
      rw [he] at hlt'; exact absurd hlt' (invariantLexLt_irrefl _)
    rcases List.eq_nil_or_concat L with hL | ⟨L', x', hL⟩
    · have hz : xs = zs := by rw [hxs, hL, List.nil_append]
      rw [hz] at hinvq hrun ⊢
      refine ⟨?_, b, hb, ?_⟩
      · have key := (invariantLexLt_append_left_iff (L := Δ.invariantList P zs)).mpr (invariantLexLt_cons_nil (untopOrZero (Δ.nextStageInvariant P zs)) T)
        rw [List.append_nil] at key
        rw [hT, hinvq, ← hA.2.2]; exact key
      · have hgen : (y, b) ∈ Δ.coeffGens (Δ.fieldsVanishingOn zs) (Δ.stageGens q zs) (recipWithTop ⊤) := by
          refine ⟨g, b, m, hgb, hyw, ?_, hb⟩
          show b = b - (m : ℚ) * 0; ring
        exact fst_mem_rees_of_mem_gens _ hgen le_rfl
    · rw [List.concat_eq_append] at hL
      have hz : xs = L' ++ x' :: zs := by rw [hxs, hL, List.append_assoc, List.singleton_append]
      rw [hz] at hinvq hrun ⊢
      have hc2 := (isContactSystem_of_append Δ L' hrun.1).1
      have hqne : Δ.nextStageInvariant q zs ≠ ⊤ := hc2.2.1
      obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hqne
      obtain ⟨T', hT'⟩ := invariantList_append_of_ne_nil Δ q (L' ++ [x']) zs (by simp)
      rw [List.append_assoc, List.singleton_append] at hT'
      rw [← hβ] at hρlt
      have hρβ : ρ < β := WithTop.coe_lt_coe.mp hρlt
      have hβ0 : 0 < β := lt_of_le_of_lt hρ0 hρβ
      have hd : 0 < b - m * recipWithTop (Δ.nextStageInvariant q zs) := by
        rw [← hβ]
        show 0 < b - m * (1 / β)
        rw [hρm] at hρβ
        have h1 : (m : ℚ) < β * b := (div_lt_iff₀ hb).mp hρβ
        have h2 : (m : ℚ) / β < b := (div_lt_iff₀ hβ0).mpr (by linarith)
        have h3 : (m : ℚ) * (1 / β) = m / β := by ring
        linarith
      refine ⟨?_, b - m * recipWithTop (Δ.nextStageInvariant q zs), hd, ?_⟩
      · rw [hT, hinvq, hT', hA.2.2, heρ, ← hβ]
        exact invariantLexLt_append_left_iff.mpr (invariantLexLt_cons_cons.mpr (Or.inl hρβ))
      · have hgen : (y, b - m * recipWithTop (Δ.nextStageInvariant q zs)) ∈ Δ.stageGens q (x' :: zs) :=
          ⟨g, b, m, hgb, hyw, rfl, hd⟩
        have h1 : y ∈ Δ.stageRees q (x' :: zs) (b - m * recipWithTop (Δ.nextStageInvariant q zs)) := fst_mem_rees_of_mem_gens _ hgen le_rfl
        have h2 := c_le_c_append Δ hD q hq hR L' hrun.1 _ h1
        exact (StageStability.reesClosureIsLeastStable Δ q hD hq hR _ hrun.1 ⊤ htop0).1.2.1 _ h2

lemma invariantLexLt_of_invariantLexLe_of_invariantLexLt {u v w : List ℚ} (h1 : InvariantLexLe u v) (h2 : InvariantLexLt v w) : InvariantLexLt u w := by
  rcases h1 with rfl | h1
  · exact h2
  · exact invariantLexLt_trans h1 h2

lemma exists_nbhd_invariantLexLe (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{u}) (hD : Δ.IsLieDatum) (q : Ideal M) (hq : q.IsPrime) (hR : Δ.ideal ≤ q) :
    ∃ h ∉ q, ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P → h ∉ P → InvariantLexLe (Δ.invariantAt P) (Δ.invariantAt q) := by
  obtain ⟨-, xs, hxs, -⟩ := ContactStages.contactsLeRankAndRunExists Δ q hD hq hR
  obtain ⟨h, hhq, H⟩ := exists_nbhd_invariantLexLe_and_stages_of_isCompleteContactSystem Δ hRL2 hD q hq hR xs hxs
  exact ⟨h, hhq, fun P hP hRP hhP => (H P hP hRP hhP).1⟩

theorem isClosed_setOf_invariantLexLe (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{u}) (hD : Δ.IsLieDatum) (v : List ℚ) :
    IsClosed {P : PrimeSpectrum M | Δ.ideal ≤ P.asIdeal ∧ InvariantLexLe v (Δ.invariantAt P.asIdeal)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro P0 hP0
  have hP0' : ¬ (Δ.ideal ≤ P0.asIdeal ∧ InvariantLexLe v (Δ.invariantAt P0.asIdeal)) := hP0
  by_cases hR : Δ.ideal ≤ P0.asIdeal
  · have hlt : InvariantLexLt (Δ.invariantAt P0.asIdeal) v := not_invariantLexLe_iff_invariantLexLt.mp (fun h => hP0' ⟨hR, h⟩)
    obtain ⟨h, hh, H⟩ := exists_nbhd_invariantLexLe Δ hRL2 hD P0.asIdeal P0.isPrime hR
    refine ⟨(PrimeSpectrum.basicOpen h : Set (PrimeSpectrum M)), ?_,
      (PrimeSpectrum.basicOpen h).isOpen, (PrimeSpectrum.mem_basicOpen _ _).mpr hh⟩
    intro P hP
    rw [Set.mem_compl_iff]
    rintro ⟨hRP, hle⟩
    have h1 := H P.asIdeal P.isPrime hRP ((PrimeSpectrum.mem_basicOpen _ _).mp hP)
    exact invariantLexLt_irrefl _ (invariantLexLt_of_invariantLexLe_of_invariantLexLt (invariantLexLe_trans hle h1) hlt)
  · obtain ⟨f, hfR, hfP⟩ := SetLike.not_le_iff_exists.mp hR
    refine ⟨(PrimeSpectrum.basicOpen f : Set (PrimeSpectrum M)), ?_,
      (PrimeSpectrum.basicOpen f).isOpen, (PrimeSpectrum.mem_basicOpen _ _).mpr hfP⟩
    intro P hP
    rw [Set.mem_compl_iff]
    rintro ⟨hRP, -⟩
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hP (hRP hfR)

theorem exists_max_inv_on_zeroLocus (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{u}) (hD : Δ.IsLieDatum) (I : Ideal M) (hRI : Δ.ideal ≤ I)
    (hne : ∃ P : Ideal M, P.IsPrime ∧ I ≤ P) :
    ∃ v, (∃ P : Ideal M, P.IsPrime ∧ I ≤ P ∧ Δ.invariantAt P = v) ∧
      ∀ P : Ideal M, P.IsPrime → I ≤ P → InvariantLexLe (Δ.invariantAt P) v := by
  classical
  have hs : IsCompact (PrimeSpectrum.zeroLocus (I : Set M)) :=
    (PrimeSpectrum.isClosed_zeroLocus _).isCompact
  have memI : ∀ P : PrimeSpectrum M, P ∈ PrimeSpectrum.zeroLocus (I : Set M) → I ≤ P.asIdeal :=
    fun P hP x hx => (PrimeSpectrum.mem_zeroLocus _ _).mp hP hx
  have key : ∀ P : PrimeSpectrum M, P ∈ PrimeSpectrum.zeroLocus (I : Set M) →
      ∃ h ∉ P.asIdeal, ∀ P' : Ideal M, P'.IsPrime → Δ.ideal ≤ P' → h ∉ P' →
        InvariantLexLe (Δ.invariantAt P') (Δ.invariantAt P.asIdeal) :=
    fun P hP => exists_nbhd_invariantLexLe Δ hRL2 hD P.asIdeal P.isPrime (le_trans hRI (memI P hP))
  obtain ⟨t, ht⟩ := hs.elim_nhds_subcover'
    (fun P hP => (PrimeSpectrum.basicOpen (Classical.choose (key P hP)) : Set (PrimeSpectrum M)))
    (fun P hP => ((PrimeSpectrum.basicOpen _).isOpen).mem_nhds
      ((PrimeSpectrum.mem_basicOpen _ _).mpr (Classical.choose_spec (key P hP)).1))
  obtain ⟨P0, hP0, hIP0⟩ := hne
  have hmem0 : (⟨P0, hP0⟩ : PrimeSpectrum M) ∈ PrimeSpectrum.zeroLocus (I : Set M) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun x hx => hIP0 hx)
  have htne : t.Nonempty := by
    obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.mp (ht hmem0)
    exact ⟨x, hx⟩
  obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image t (fun x => padTop (Δ.invariantAt x.1.asIdeal)) htne
  refine ⟨Δ.invariantAt x0.1.asIdeal, ⟨x0.1.asIdeal, x0.1.isPrime, memI _ x0.2, rfl⟩, fun P hP hIP => ?_⟩
  have hmem : (⟨P, hP⟩ : PrimeSpectrum M) ∈ PrimeSpectrum.zeroLocus (I : Set M) :=
    (PrimeSpectrum.mem_zeroLocus _ _).mpr (fun x hx => hIP hx)
  obtain ⟨x, hx, hPx⟩ := Set.mem_iUnion₂.mp (ht hmem)
  have h1 := (Classical.choose_spec (key x.1 x.2)).2 P hP (le_trans hRI hIP)
    ((PrimeSpectrum.mem_basicOpen _ _).mp hPx)
  exact invariantLexLe_trans h1 (invariantLexLe_iff_padTop_le.mpr (hmax x hx))

theorem invariantUpperSemicontinuous_of_invariantIndependentOfContacts (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{u}) : AnyUniverse.InvariantUpperSemicontinuous.{u} := by
  intro M _ Δ hD
  exact ⟨fun I hRI hne => exists_max_inv_on_zeroLocus Δ hRL2 hD I hRI hne, fun v => isClosed_setOf_invariantLexLe Δ hRL2 hD v,
    fun q hq hR xs hxs => exists_nbhd_invariantLexLe_and_stages_of_isCompleteContactSystem Δ hRL2 hD q hq hR xs hxs⟩

theorem invariantUpperSemicontinuous : AnyUniverse.InvariantUpperSemicontinuous.{u} := invariantUpperSemicontinuous_of_invariantIndependentOfContacts ContactIndependence.invariantIndependentOfContacts

end Foliation.AllRanks.Resolution.Semicontinuity

end
