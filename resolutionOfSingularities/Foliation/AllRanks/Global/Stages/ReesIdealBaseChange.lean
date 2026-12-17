import Foliation.AllRanks.Global.Stages.ChartRingHomExt
import Foliation.AllRanks.Global.Stages.RootAdjoinedRingAwayDerivations
import Foliation.AllRanks.Global.Stages.ReesAlgebraNearPrime
import Foliation.AllRanks.Resolution.ReesFamiliesAndDerivationDegree

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

theorem intDerivation_away_comp_eq_sum {A : Type u} [CommRing A] (h : A) {L : Type u} [CommRing L]
    (lam : Localization.Away h →+* L) {r : ℕ} (E : IntDerivation L) (Dh : Fin r → IntDerivation (Localization.Away h)) (c : Fin r → L)
    (hA : ∀ a, E (lam (algebraMap A _ a)) = ∑ j, c j * lam (Dh j (algebraMap A _ a))) :
    ∀ x, E (lam x) = ∑ j, c j * lam (Dh j x) := by
  intro x
  have key := Foliation.AllRanks.Global.Stages.RootAdjoinedRingAway.leibniz_eq_zero_of_isLocalization (Submonoid.powers h) lam
    (fun x => E (lam x) - ∑ j, c j * lam (Dh j x))
    (fun a b => by
      have hs : ∑ j, c j * lam (Dh j (a * b)) =
          lam a * ∑ j, c j * lam (Dh j b) + lam b * ∑ j, c j * lam (Dh j a) := by
        simp only [Derivation.leibniz, smul_eq_mul, _root_.map_add, _root_.map_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl (fun j _ => by ring)
      simp only [_root_.map_mul]
      rw [hs, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring)
    (fun a => sub_eq_zero.mpr (hA a)) x
  exact sub_eq_zero.mp key

theorem invariantAt_and_terminalReesAt_of_baseChange {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (Δ' : DerivationDatum M') (σ : M →+* M')
    (hD : Δ.IsLieDatum) (hD' : Δ'.IsLieDatum) (h : Δ'.rank = Δ.rank) (g : Matrix (Fin Δ.rank) (Fin Δ.rank) M') (hg : IsUnit g.det)
    (hact : ∀ i f, Δ'.derivation (Fin.cast h.symm i) (σ f) = ∑ j, g i j * σ (Δ.derivation j f)) (hR : Δ'.ideal = Δ.ideal.map σ)
    (q' : Ideal M') (hq' : q'.IsPrime) (hR' : Δ'.ideal ≤ q') :
    Δ'.invariantAt q' = Δ.invariantAt (q'.comap σ) ∧ FiltrationEqAt q' (Δ'.terminalReesAt q') (fun e => (Δ.terminalReesAt (q'.comap σ) e).map σ) := by
  obtain ⟨D'', hcomp, hso, hRe⟩ := exists_ders_of_invertible_change_of_basis Δ Δ' σ h g hg hact hR
  have hq : (q'.comap σ).IsPrime := Ideal.IsPrime.comap σ
  have hRq : Δ.ideal ≤ q'.comap σ := Ideal.map_le_iff_le_comap.mp (by rw [← hR]; exact hR')
  obtain ⟨xs0, hrun0, -⟩ := (AnyUniverse.contactsLeRankAndRunExists Δ (q'.comap σ) hD hq hRq).2
  have hb := StageComparison.isCompleteContactSystem_baseChange Δ σ D'' hD hcomp (q'.comap σ) hRq q' rfl xs0 hrun0
  have hrun' : Δ'.IsCompleteContactSystem q' (xs0.map σ) := (isCompleteContactSystem_iff_of_sameOperators hso hRe q' _).mp hb.1
  have h2' := (AnyUniverse.invariantIndependentOfContacts Δ' q' hD' hq' hR').2 _ hrun'
  have h2 := (AnyUniverse.invariantIndependentOfContacts Δ (q'.comap σ) hD hq hRq).2 xs0 hrun0
  refine ⟨?_, ?_⟩
  · rw [h2'.1, ← invariantList_eq_of_sameOperators hso hRe q' (xs0.map σ), hb.2.1, ← h2.1]
  · have e3 := hb.2.2
    rw [J_eq_of_sameOperators hso hRe q' (xs0.map σ)] at e3
    have e4 := filtrationEqAt_map σ q' hq' _ _ (filtrationEqAt_symm h2.2)
    exact filtrationEqAt_trans hq' h2'.2 (filtrationEqAt_trans hq' e3 e4)

section local_tools

variable {A : Type u} [CommRing A]

theorem ideal_le_of_forall_prime_exists_mul_mem (I J : Ideal A) (h : ∀ P : Ideal A, P.IsPrime → ∀ y ∈ I, ∃ u ∉ P, u * y ∈ J) :
    I ≤ J := by
  intro y hy
  let K : Ideal A :=
    { carrier := {u | u * y ∈ J}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, add_mul] at ha hb ⊢
        exact J.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c u hu => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, mul_assoc] at hu ⊢
        exact J.mul_mem_left c hu }
  by_cases hK : K = ⊤
  · have h1 : (1 : A) ∈ K := (Ideal.eq_top_iff_one K).mp hK
    have h2 : (1 : A) * y ∈ J := h1
    rwa [one_mul] at h2
  · obtain ⟨P, hP, hKP⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨u, hu, huy⟩ := h P hP.isPrime y hy
    exact absurd (hKP (show u ∈ K from huy)) hu

theorem eq_of_forall_prime_filtrationEqAt {C C' : ℚ → Ideal A} (h : ∀ P : Ideal A, P.IsPrime → FiltrationEqAt P C C') : C = C' := by
  funext e
  apply le_antisymm
  · exact ideal_le_of_forall_prime_exists_mul_mem _ _ (fun P hP y hy => (h P hP).1 e y hy)
  · exact ideal_le_of_forall_prime_exists_mul_mem _ _ (fun P hP y hy => (h P hP).2 e y hy)

theorem filtrationLeAt_of_filtrationTrivialAt {P : Ideal A} {C C' : ℚ → Ideal A} (h' : FiltrationTrivialAt P C') : FiltrationLeAt P C C' := by
  intro e y _
  obtain ⟨f, hf, hfP⟩ := SetLike.not_le_iff_exists.mp (h' e)
  exact ⟨f, hfP, Ideal.mul_mem_right y _ hf⟩

theorem filtrationEqAt_of_filtrationTrivialAt {P : Ideal A} {C C' : ℚ → Ideal A} (h : FiltrationTrivialAt P C) (h' : FiltrationTrivialAt P C') : FiltrationEqAt P C C' :=
  ⟨filtrationLeAt_of_filtrationTrivialAt h', filtrationLeAt_of_filtrationTrivialAt h⟩

theorem pow_mem_of_mem_one_of_isReesFiltration {C : ℚ → Ideal A} (hC : IsReesFiltration C) {x : A} (hx : x ∈ C 1) :
    ∀ n : ℕ, x ^ n ∈ C n
  | 0 => by
    rw [pow_zero, Nat.cast_zero, hC.1 0 le_rfl]
    exact Submodule.mem_top
  | n + 1 => by
    rw [pow_succ]
    have := hC.2.2 n 1 (Ideal.mul_mem_mul (pow_mem_of_mem_one_of_isReesFiltration hC hx n) hx)
    push_cast
    exact this

theorem filtrationTrivialAt_of_mem_one_notMem {C : ℚ → Ideal A} (hC : IsReesFiltration C) {P : Ideal A} (hP : P.IsPrime) {x : A} (hx : x ∈ C 1)
    (hxP : x ∉ P) : FiltrationTrivialAt P C := by
  intro e hle
  have h1 := pow_mem_of_mem_one_of_isReesFiltration hC hx ⌈e⌉₊
  have h2 : C (⌈e⌉₊ : ℚ) ≤ C e := hC.2.1 (Nat.le_ceil e)
  exact hxP (hP.mem_of_pow_mem _ (hle (h2 h1)))

theorem filtrationTrivialAt_map {B : Type u} [CommRing B] (φ : A →+* B) {P : Ideal B} {C : ℚ → Ideal A}
    (h : FiltrationTrivialAt (P.comap φ) C) : FiltrationTrivialAt P (fun e => (C e).map φ) := by
  intro e hle
  apply h e
  intro x hx
  exact Ideal.mem_comap.mpr (hle (Ideal.mem_map_of_mem φ hx))

end local_tools

theorem chartHypotheses_rel_mem_reesIdeal_one {M : Type u} [CommRing M] {r : ℕ} {ci : BlowupChartData M r} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ}
    (h : ci.ChartHypotheses Δ hr v) : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chartHypotheses_at_prime {M : Type u} [CommRing M] {r : ℕ} {ci : BlowupChartData M r} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ}
    (h : ci.ChartHypotheses Δ hr v) :
    ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P →
      InvariantLexLe (Δ.invariantAt P) v ∧ (Δ.invariantAt P = v → FiltrationEqAt P ci.reesIdeal (Δ.terminalReesAt P) ∧ Δ.IsCompleteContactSystem P ci.contactList) ∧
      (InvariantLexLt (Δ.invariantAt P) v → FiltrationTrivialAt P ci.reesIdeal) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem reesIdeal_map_eq_of_baseChange {M L : Type u} [CommRing M] [CommRing L] (Δ : DerivationDatum M) (ΔL : DerivationDatum L) (lam : M →+* L)
    (hD : Δ.IsLieDatum) (hDL : ΔL.IsLieDatum) (h : ΔL.rank = Δ.rank) (g : Matrix (Fin Δ.rank) (Fin Δ.rank) L) (hg : IsUnit g.det)
    (hact : ∀ i f, ΔL.derivation (Fin.cast h.symm i) (lam f) = ∑ j, g i j * lam (Δ.derivation j f)) (hR : ΔL.ideal = Δ.ideal.map lam)
    (vc : List ℚ) (ci : BlowupChartData M Δ.rank) (hci : ci.ChartHypotheses Δ rfl vc) (cL : BlowupChartData L ΔL.rank)
    (hcL : cL.ChartHypotheses ΔL rfl vc) (e : ℚ) : (ci.reesIdeal e).map lam = cL.reesIdeal e := by
  have key : ∀ P : Ideal L, P.IsPrime → FiltrationEqAt P (fun e => (ci.reesIdeal e).map lam) cL.reesIdeal := by
    intro P hP
    have hq : (P.comap lam).IsPrime := Ideal.IsPrime.comap lam
    by_cases hRP : ΔL.ideal ≤ P
    · have hRq : Δ.ideal ≤ P.comap lam := Ideal.map_le_iff_le_comap.mp (by rw [← hR]; exact hRP)
      obtain ⟨hinv, hJ⟩ := invariantAt_and_terminalReesAt_of_baseChange Δ ΔL lam hD hDL h g hg hact hR P hP hRP
      obtain ⟨hle, heq, hlt⟩ := chartHypotheses_at_prime hci _ hq hRq
      obtain ⟨-, heq', hlt'⟩ := chartHypotheses_at_prime hcL P hP hRP
      rcases hle with h1 | h1
      · have e1 := filtrationEqAt_map lam P hP _ _ (heq h1).1
        have e2 := (heq' (hinv.trans h1)).1
        exact filtrationEqAt_trans hP e1 (filtrationEqAt_trans hP (filtrationEqAt_symm hJ) (filtrationEqAt_symm e2))
      · have t1 := filtrationTrivialAt_map lam (hlt h1)
        have t2 := hlt' (by rw [hinv]; exact h1)
        exact filtrationEqAt_of_filtrationTrivialAt t1 t2
    · obtain ⟨x, hx, hxP⟩ := SetLike.not_le_iff_exists.mp hRP
      have hRq : ¬ Δ.ideal ≤ P.comap lam := fun hle => hRP (by rw [hR, Ideal.map_le_iff_le_comap]; exact hle)
      obtain ⟨x0, hx0, hx0P⟩ := SetLike.not_le_iff_exists.mp hRq
      have t1 := filtrationTrivialAt_map lam (filtrationTrivialAt_of_mem_one_notMem (StageStability.isReesFiltration_rees _) hq (chartHypotheses_rel_mem_reesIdeal_one hci x0 hx0) hx0P)
      have t2 := filtrationTrivialAt_of_mem_one_notMem (StageStability.isReesFiltration_rees _) hP (chartHypotheses_rel_mem_reesIdeal_one hcL x hx) hxP
      exact filtrationEqAt_of_filtrationTrivialAt t1 t2
  exact congrFun (eq_of_forall_prime_filtrationEqAt key) e

end Foliation.AllRanks.Global.Stages

end
