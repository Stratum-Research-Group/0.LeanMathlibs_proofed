import Desingularization.LogResolution.ThickLocalUniformization.BallLiftDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Filter Topology

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_add_le_of_le {x y : F} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of_le {x y : F} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact norm_add_le_of_le hx (by rwa [norm_neg])

omit [IsUltrametricDist F] in
theorem norm_mul_le_of_le {x y : F} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem norm_sum_le_of_le {α : Type*} (s : Finset α) (f : α → F) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h

theorem induction_of_spansByPMonomials {p : ℕ} {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R} (ht : SpansByPMonomials p t)
    (S : R → Prop) (h0 : S 0) (h1 : S 1) (ha : ∀ x y, S x → S y → S (x + y)) (hm : ∀ x y, S x → S y → S (x * y))
    (hti : ∀ i, S (t i)) (hp : ∀ a, S (a ^ p)) (f : R) : S f := by
  obtain ⟨a, rfl⟩ := ht f
  refine Finset.sum_induction _ S ha h0 fun I _ => hm _ _ ?_ (hp _)
  refine Finset.prod_induction _ S hm h1 fun i _ => ?_
  induction (I i : ℕ) with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact hm _ _ ih (hti i)
end

variable (p : ℕ) [Fact p.Prime]

theorem normSubLeOfCoordinates : NormSubLeOfCoordinates.{u} p := by
  intro R F _ _ _ _ _ ι _ _ t ht P Q hP hQ θ ε hθ hε hc hti f
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hc 0)
  have step : ∀ n : ℕ, ∀ f, ‖Q f - P f‖ ≤ max ε (θ ^ (n + 1)) := by
    intro n
    induction n with
    | zero => intro f; simpa using Or.inr (hc f)
    | succ n ih =>
      refine induction_of_spansByPMonomials ht (fun f => ‖Q f - P f‖ ≤ max ε (θ ^ (n + 1 + 1))) (by simpa using Or.inl hε)
        (by simpa using Or.inl hε) ?_ ?_ (fun i => (hti i).trans (le_max_left _ _)) ?_
      · intro x y hx hy
        have : Q (x + y) - P (x + y) = (Q x - P x) + (Q y - P y) := by simp only [map_add]; ring
        rw [this]
        exact norm_add_le_of_le hx hy
      · intro x y hx hy
        have : Q (x * y) - P (x * y) = Q x * (Q y - P y) + P y * (Q x - P x) := by
          simp only [map_mul]; ring
        rw [this]
        exact norm_add_le_of_le ((norm_mul_le_of_le (hQ x) hy).trans (one_mul _).le) ((norm_mul_le_of_le (hP y) hx).trans (one_mul _).le)
      · intro a
        rw [map_pow, map_pow, ← sub_pow_char, norm_pow]
        set z := ‖Q a - P a‖ with hz
        have hz0 : 0 ≤ z := norm_nonneg _
        have hzθ : z ≤ θ := hc a
        have h2 : z ^ p ≤ z ^ 2 := pow_le_pow_of_le_one hz0 (hzθ.trans hθ.le) hp2
        refine h2.trans ?_
        rcases le_max_iff.1 (ih a) with h | h
        · refine le_max_of_le_left ?_
          have : z ≤ ε := h
          nlinarith
        · refine le_max_of_le_right ?_
          have h' : z ≤ θ ^ (n + 1) := h
          rw [pow_succ θ (n + 1), sq]
          exact mul_le_mul h' hzθ hz0 (by positivity)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖Q f - P f‖ := hε.trans_lt hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hθ
  have h1 : θ ^ (n + 1) ≤ θ ^ n := pow_le_pow_of_le_one hθ0 hθ.le (Nat.le_succ n)
  rcases le_max_iff.1 (step n f) with h | h <;> linarith

theorem existsDualDerivations : ExistsDualDerivations.{u} p := by
  intro R _ _ ι _ _ t ht
  obtain ⟨b, hb⟩ := PBasisComponents.kaehlerBasisOfPBasis (p := p) R t ht
  refine ⟨fun i => (b.coord i).compDer (KaehlerDifferential.D ℤ R), fun i j => ?_⟩
  show b.coord i (KaehlerDifferential.D ℤ R (t j)) = _
  rw [← hb j, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

section
variable (F : Type u) [NormedField F] [IsUltrametricDist F]

def unitBallSubring : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun ha hb => (norm_mul_le_of_le ha hb).trans (one_mul _).le
  one_mem' := by simp
  add_mem' := fun ha hb => norm_add_le_of_le ha hb
  zero_mem' := by simp
  neg_mem' := fun ha => by simpa using ha

variable {F}
theorem mem_span_pow_smul_top_iff (ϖ : unitBallSubring F) (h0 : (ϖ : F) ≠ 0) (n : ℕ) (x : unitBallSubring F) :
    x ∈ (Ideal.span {ϖ} ^ n • ⊤ : Submodule (unitBallSubring F) (unitBallSubring F)) ↔ ‖(x : F)‖ ≤ ‖(ϖ : F)‖ ^ n := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have ha : ‖(a : F)‖ ≤ 1 := a.2
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
    rw [← norm_pow]
    exact (norm_mul_le_of_le ha le_rfl).trans (one_mul _).le
  · intro h
    have hn : (ϖ : F) ^ n ≠ 0 := pow_ne_zero n h0
    refine ⟨⟨(x : F) / (ϖ : F) ^ n, ?_⟩, Subtype.ext ?_⟩
    · show ‖(x : F) / (ϖ : F) ^ n‖ ≤ 1
      rw [norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    · simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      exact div_mul_cancel₀ _ hn

theorem isAdicComplete_unitBallSubring_span [CompleteSpace F] (ϖ : unitBallSubring F) (h0 : (ϖ : F) ≠ 0) (h1 : ‖(ϖ : F)‖ < 1) :
    IsAdicComplete (Ideal.span {ϖ}) (unitBallSubring F) where
  haus' := by
    intro x hx
    apply Subtype.ext
    have : ∀ n, ‖(x : F)‖ ≤ ‖(ϖ : F)‖ ^ n :=
      fun n => (mem_span_pow_smul_top_iff ϖ h0 n x).1 (SModEq.zero.1 (hx n))
    have h := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1) this
    simpa using h
  prec' := by
    intro f hf
    have hb : ∀ {m n}, m ≤ n → ‖(f m : F) - f n‖ ≤ ‖(ϖ : F)‖ ^ m := fun {m n} h => by
      have := (mem_span_pow_smul_top_iff ϖ h0 m _).1 (SModEq.sub_mem.1 (hf h))
      simpa using this
    have hc : CauchySeq fun n => (f n : F) := by
      refine cauchySeq_of_le_tendsto_0' (fun n => ‖(ϖ : F)‖ ^ n) (fun n m h => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1)
      rw [dist_eq_norm]
      exact hb h
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hL1 : ‖L‖ ≤ 1 := le_of_tendsto' hL.norm fun n => (f n).2
    refine ⟨⟨L, hL1⟩, fun n => SModEq.sub_mem.2 ((mem_span_pow_smul_top_iff ϖ h0 n _).2 ?_)⟩
    have : Tendsto (fun m => ‖(f n : F) - f m‖) atTop (𝓝 ‖(f n : F) - L‖) :=
      (tendsto_const_nhds.sub hL).norm
    exact le_of_tendsto this (eventually_atTop.2 ⟨n, fun m hm => hb hm⟩)
end

theorem existsPointWithCoordinates : ExistsPointWithCoordinates.{u} p := by
  intro R F _ _ _ _ _ _ ι _ _ t ht P hP s δ hδ0 hδ hs
  by_cases hall : ∀ i, s i = P (t i)
  · exact ⟨P, fun i => (hall i).symm, hP, fun f => by simpa using hδ0⟩
  push Not at hall
  obtain ⟨i₁, hi₁⟩ := hall
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖s i - P (t i)‖) ⟨i₁, Finset.mem_univ _⟩
  have h0 : s i₀ - P (t i₀) ≠ 0 := by
    intro h
    have := hi₀ i₁ (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact hi₁ (sub_eq_zero.1 (norm_le_zero_iff.1 this))
  let ϖ : unitBallSubring F := ⟨s i₀ - P (t i₀), (hs i₀).trans hδ.le⟩
  have hs1 : ∀ i, ‖s i‖ ≤ 1 := fun i => by
    have : s i = (s i - P (t i)) + P (t i) := by ring
    rw [this]
    exact norm_add_le_of_le ((hs i).trans hδ.le) (hP _)
  let P₀ : R →+* unitBallSubring F := P.codRestrict (unitBallSubring F) hP
  have hmem : ∀ x : unitBallSubring F, x ∈ Ideal.span {ϖ} ↔ ‖(x : F)‖ ≤ ‖(ϖ : F)‖ := fun x => by
    have := mem_span_pow_smul_top_iff ϖ h0 1 x
    rwa [pow_one, pow_one, smul_eq_mul, Ideal.mul_top] at this
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := PBasisComponents.pBasisLiftUniqueOfAdicComplete (p := p) R (unitBallSubring F) t ht (Ideal.span {ϖ})
    (isAdicComplete_unitBallSubring_span ϖ h0 ((hs i₀).trans_lt hδ)) ((Ideal.Quotient.mk _).comp P₀) (fun i => ⟨s i, hs1 i⟩)
    (fun i => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq, hmem]
      exact hi₀ i (Finset.mem_univ _))
  refine ⟨(unitBallSubring F).subtype.comp φ, fun i => by simp [h2 i], fun f => (φ f).2, fun f => ?_⟩
  have := RingHom.congr_fun h1 f
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, hmem] at this
  exact this.trans (hs i₀)

end Desingularization.LogResolution.ThickLocalUniformization.DualDerivations
