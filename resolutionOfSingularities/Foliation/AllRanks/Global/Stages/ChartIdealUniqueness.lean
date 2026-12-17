import Foliation.AllRanks.Global.Stages.ChartDataNearPrime
import Foliation.AllRanks.Resolution.ReesFamiliesAndDerivationDegree

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

variable {M : Type u} [CommRing M]

theorem mem_of_local_multiple (I : Ideal M) (y : M) (h : ∀ P : Ideal M, P.IsPrime → ∃ u ∉ P, u * y ∈ I) : y ∈ I := by
  let K : Ideal M :=
    { carrier := {u | u * y ∈ I}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, add_mul] at ha hb ⊢; exact I.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at ha ⊢; exact I.mul_mem_left c ha }
  by_contra hy
  have hK : K ≠ ⊤ := by
    intro hK
    have h1 : (1 : M) ∈ K := hK ▸ Submodule.mem_top
    exact hy (by simpa [K] using h1)
  obtain ⟨P, hP, hKP⟩ := Ideal.exists_le_maximal K hK
  obtain ⟨u, hu, huy⟩ := h P hP.isPrime
  exact hu (hKP huy)

theorem pow_mem_rees' (S : Set (M × ℚ)) (r0 : M) (h : r0 ∈ reesOfGens S 1) : ∀ n : ℕ, r0 ^ n ∈ reesOfGens S n
  | 0 => by
    rw [pow_zero, Nat.cast_zero, (StageStability.isReesFiltration_rees S).1 0 le_rfl]; exact Submodule.mem_top
  | n + 1 => by
    rw [pow_succ, Nat.cast_succ]
    exact StageStability.rees_mul_le_rees_add S n 1 (Ideal.mul_mem_mul (pow_mem_rees' S r0 h n) h)

theorem jr_le_of_hyp {r : ℕ} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ} (c co : BlowupChartData M r)
    (hc : c.ChartHypotheses Δ hr v) (hco : co.ChartHypotheses Δ hr v) : ∀ e, c.reesIdeal e ≤ co.reesIdeal e := by
  intro e y hy
  apply mem_of_local_multiple
  intro P hP
  by_cases hRP : Δ.ideal ≤ P
  · obtain ⟨hle, heq, hlt⟩ := chartHypotheses_at_prime' hc P hP hRP
    obtain ⟨-, heqo, hlto⟩ := chartHypotheses_at_prime' hco P hP hRP
    rcases hle with hv | hv
    · obtain ⟨u1, hu1, h1⟩ := (heq hv).1.1 e y hy
      obtain ⟨u2, hu2, h2⟩ := (heqo hv).1.2 e _ h1
      exact ⟨u2 * u1, fun hm => (hP.mem_or_mem hm).elim hu2 hu1, by rw [mul_assoc]; exact h2⟩
    · obtain ⟨u, hu, huP⟩ := Set.not_subset.mp (hlto hv e)
      exact ⟨u, huP, Ideal.mul_mem_right y _ hu⟩
  · obtain ⟨r0, hr0, hr0P⟩ := Set.not_subset.mp hRP
    have h1 : r0 ∈ co.reesIdeal 1 := hco.2.2.2.2.2.2.2.2.2.2.2.2.1 r0 hr0
    have hn : r0 ^ ⌈e⌉₊ ∈ co.reesIdeal e :=
      rees_anti _ (Nat.le_ceil e) (pow_mem_rees' _ r0 h1 ⌈e⌉₊)
    exact ⟨r0 ^ ⌈e⌉₊, fun hm => hr0P (hP.mem_of_pow_mem _ hm), Ideal.mul_mem_right y _ hn⟩

theorem jr_eq_of_hyp {r : ℕ} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ} (c co : BlowupChartData M r)
    (hc : c.ChartHypotheses Δ hr v) (hco : co.ChartHypotheses Δ hr v) : ∀ e, c.reesIdeal e = co.reesIdeal e := fun e =>
  le_antisymm (jr_le_of_hyp c co hc hco e) (jr_le_of_hyp co c hco hc e)

theorem hyp_recombine_contacts {r : ℕ} {Δ : DerivationDatum M} {hr : Δ.rank = r} {v : List ℚ} (c co : BlowupChartData M r)
    (hc : c.ChartHypotheses Δ hr v) (hco : co.ChartHypotheses Δ hr v) :
    ∃ (hp : co.numContacts = c.numContacts) (hk : co.complementRank = c.complementRank),
      ({ c with
          contact := (fun l => co.contact (Fin.cast hp.symm l))
          transversalField := (fun l => co.transversalField (Fin.cast hp.symm l))
          β := (fun t => co.β (Fin.cast hk.symm t)) } : BlowupChartData M r).ChartHypotheses Δ hr v := by
  have hJ := jr_eq_of_hyp c co hc hco
  have hp : co.numContacts = c.numContacts := by
    have e := congrArg List.length (hco.2.2.2.1.symm.trans hc.2.2.2.1)
    simpa only [List.length_ofFn] using e
  have hk : co.complementRank = c.complementRank := by
    have h1 := hc.2.2.2.2.1
    have h2 := hco.2.2.2.2.1
    omega
  refine ⟨hp, hk, ?_⟩
  rcases c with ⟨p, k, a, x, Y, β, w, N, wa, SJ, F⟩
  rcases co with ⟨po, ko, ao, xo, Yo, βo, wo, No, wao, SJo, Fo⟩
  simp only at hp hk
  subst hp
  subst hk
  have ha : ao = a := List.ofFn_injective (hco.2.2.2.1.symm.trans hc.2.2.2.1)
  subst ha
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hc
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := hco
  have k1 : ∀ e, ∀ y, y ∈ BlowupChartData.reesIdeal (⟨po, ko, ao, xo, Yo, βo, wo, No, wao, SJo, Fo⟩ : BlowupChartData M r) e →
      y ∈ BlowupChartData.reesIdeal (⟨po, ko, ao, x, Y, β, w, N, wa, SJ, F⟩ : BlowupChartData M r) e :=
    fun e y hy => (hJ e).symm ▸ hy
  have k2 : ∀ e, ∀ y, y ∈ BlowupChartData.reesIdeal (⟨po, ko, ao, x, Y, β, w, N, wa, SJ, F⟩ : BlowupChartData M r) e →
      y ∈ BlowupChartData.reesIdeal (⟨po, ko, ao, xo, Yo, βo, wo, No, wao, SJo, Fo⟩ : BlowupChartData M r) e :=
    fun e y hy => hJ e ▸ hy
  refine ⟨a1, a2, a3, a4, a5, b6, b7, b8, a9, a10, a11, ?_, a13, ?_, ?_, ?_⟩
  · intro l
    exact k1 _ _ (b12 l)
  · intro i η hη e y hy
    exact k1 _ _ (b14 i η hη e y (k2 _ _ hy))
  · intro η hη e y hy
    exact k1 _ _ (b15 η hη e y (k2 _ _ hy))
  · intro P hP hRP
    obtain ⟨c1, c2, c3⟩ := a16 P hP hRP
    obtain ⟨-, d2, -⟩ := b16 P hP hRP
    exact ⟨c1, fun h => ⟨(c2 h).1, (d2 h).2⟩, c3⟩

end Foliation.AllRanks.Global.Stages

end
