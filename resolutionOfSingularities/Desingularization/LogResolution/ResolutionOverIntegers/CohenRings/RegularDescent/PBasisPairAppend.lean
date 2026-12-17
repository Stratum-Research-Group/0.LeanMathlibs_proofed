import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusSumSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
universe u

open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace FrobeniusSumApproximation

theorem isPBasis_of_equiv (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] {ι : Type*} [Fintype ι]
    (w : ι → A) {d : ℕ} (g : Fin d → A) (σ : (Fin d → Fin p) ≃ ι) (hmono : ∀ α, NilpotentLifting.monomial g α = w (σ α))
    (hsurj : Function.Surjective (frobeniusSum p w)) (huniq : ∀ c, frobeniusSum p w c = 0 → c = 0) : NilpotentLifting.IsPBasis p g := by
  have hconv : ∀ c : (Fin d → Fin p) → A,
      ∑ α, c α ^ p * NilpotentLifting.monomial g α = frobeniusSum p w (fun i => c (σ.symm i)) := by
    intro c; rw [frobeniusSum_apply, ← σ.sum_comp]; simp [hmono]
  intro a
  obtain ⟨c', hc'⟩ := hsurj a
  refine ⟨fun α => c' (σ α), ?_, ?_⟩
  · beta_reduce
    rw [hconv]; simp only [Equiv.apply_symm_apply]; exact hc'.symm
  · intro c2 hc2
    rw [hconv] at hc2
    have h0 : frobeniusSum p w ((fun i => c2 (σ.symm i)) - c') = 0 := by rw [map_sub, ← hc2, hc', sub_self]
    have h1 := huniq _ h0
    funext α
    have := congrFun h1 (σ α)
    simpa [sub_eq_zero] using this

def exponentsAppendEquiv (p e m : ℕ) : (Fin (e + m) → Fin p) ≃ (Fin e → Fin p) × (Fin m → Fin p) where
  toFun α := (fun i => α (Fin.castAdd m i), fun j => α (Fin.natAdd e j))
  invFun q := Fin.append q.1 q.2
  left_inv α := Fin.append_castAdd_natAdd
  right_inv q := Prod.ext (funext fun i => by simp) (funext fun j => by simp)

theorem monomial_append {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : ℕ) {e m : ℕ} (s : Fin e → A)
    (t : Fin m → A) (α : Fin (e + m) → Fin p) :
    NilpotentLifting.monomial (fun i => f (Fin.append s t i)) α = weight p (fun i => f (s i)) (fun j => f (t j)) (exponentsAppendEquiv p e m α) := by
  simp [NilpotentLifting.monomial, weight, exponentsAppendEquiv, Fin.prod_univ_add]

def exponentsProdEmptyEquiv (p e : ℕ) : (Fin e → Fin p) ≃ (Fin e → Fin p) × (Fin 0 → Fin p) where
  toFun α := (α, Fin.elim0)
  invFun q := q.1
  left_inv _ := rfl
  right_inv q := Prod.ext rfl (Subsingleton.elim _ _)

theorem isPBasis_quotient_of_monomial_eq_weight {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] (p : ℕ) [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ)
    (hmaxl : maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t)))
    (hdim : ringKrullDim Λ = ((m + 1 : ℕ) : WithBot ℕ∞)) (hcomp : IsAdicComplete (maximalIdeal Λ) Λ)
    (hsurj : Function.Surjective red) (hker : RingHom.ker red = maximalIdeal Λ)
    (hpb : IsPBasis p (fun i => red (s i))) (hp0 : (p : Λ) ∈ nonZeroDivisors Λ)
    {d : ℕ} (g : Fin d → Λ) (σ : (Fin d → Fin p) ≃ (Fin e → Fin p) × (Fin m → Fin p))
    (hmono : ∀ α, NilpotentLifting.monomial (fun i => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (g i)) α =
      weight p (fun i => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (s i))
        (fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) (σ α)) :
    NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (g i)) := by
  have hpm : (p : Λ) ∈ maximalIdeal Λ := by rw [hmaxl]; exact Ideal.subset_span (Set.mem_insert _ _)
  haveI : CharP (Λ ⧸ Ideal.span {(p : Λ)}) p := CharP.quotient Λ p ((mem_maximalIdeal _).mp hpm)
  have hPt : Ideal.span {(p : Λ)} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal Λ).ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hpm))
  haveI : Nontrivial (Λ ⧸ Ideal.span {(p : Λ)}) := Ideal.Quotient.nontrivial_iff.mpr hPt
  haveI : IsLocalRing (Λ ⧸ Ideal.span {(p : Λ)}) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hPker : Ideal.span {(p : Λ)} ≤ RingHom.ker red := by
    rw [hker]; exact (Ideal.span_singleton_le_iff_mem _).mpr hpm
  let redA : Λ ⧸ Ideal.span {(p : Λ)} →+* κ := Ideal.Quotient.lift _ red (fun a ha => hPker ha)
  have hsurjA : Function.Surjective redA := fun k => by
    obtain ⟨a, ha⟩ := hsurj k
    exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.lift_mk _ _ _).trans ha⟩
  have hmapm : (maximalIdeal Λ).map (Ideal.Quotient.mk (Ideal.span {(p : Λ)})) =
      Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) := by
    rw [hmaxl, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨q, hq, rfl⟩
      rcases hq with rfl | ⟨j, rfl⟩
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]; exact zero_mem _
      · exact Ideal.subset_span ⟨j, rfl⟩
    · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨t j, Or.inr ⟨j, rfl⟩, rfl⟩
  have hkerA : RingHom.ker redA =
      Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) := by
    rw [Ideal.ker_quotient_lift, hker, hmapm]
  have hdimA : ringKrullDim (Λ ⧸ Ideal.span {(p : Λ)}) = m := by
    have := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hp0 hpm
    rw [hdim] at this
    exact eq_of_add_one_eq_natCast_succ _ this
  have hpre : ∀ f : ℕ → Λ ⧸ Ideal.span {(p : Λ)},
      (∀ k, f (k + 1) - f k ∈ Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) ^ k) →
      ∃ L, ∀ k, f k - L ∈ Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) ^ k := by
    intro f hf
    obtain ⟨L, hL⟩ := exists_sub_mem_map_pow_of_isPrecomplete (maximalIdeal Λ) (Ideal.span {(p : Λ)}) hcomp.toIsPrecomplete f
      (fun k => by rw [Ideal.map_pow, hmapm]; exact hf k)
    exact ⟨L, fun k => by have := hL k; rwa [Ideal.map_pow, hmapm] at this⟩
  have hsep : ∀ y : Λ ⧸ Ideal.span {(p : Λ)},
      (∀ k, y ∈ Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) ^ k) → y = 0 := by
    intro y hy
    have hnt : Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j)) ≠ ⊤ := by
      rw [← hkerA]; exact RingHom.ker_ne_top redA
    have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing _ hnt
    have : y ∈ ⨅ k : ℕ, (Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (t j))) ^ k :=
      Submodule.mem_iInf _ |>.mpr hy
    rw [hinf] at this
    exact (Submodule.mem_bot _).mp this
  have hex := frobeniusSum_weight_surjective p redA (fun i => Ideal.Quotient.mk _ (s i)) (fun j => Ideal.Quotient.mk _ (t j))
    hsurjA hkerA hpb hpre hsep
  have hun := eq_zero_of_sum_pow_mul_weight_eq_zero p m (Λ ⧸ Ideal.span {(p : Λ)}) redA (fun i => Ideal.Quotient.mk _ (s i))
    (fun j => Ideal.Quotient.mk _ (t j)) hsurjA hkerA hdimA hpb
  exact isPBasis_of_equiv p _ _ σ hmono hex (fun c hc => hun c hc)

end FrobeniusSumApproximation

theorem isPBasisPair_append_of_frobeniusLiftBase {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsPBasisPair p (Fin.append s t) := by
  haveI := hB.noeth
  haveI := hB.isDomain
  refine ⟨hB.isSMulRegular_p, hB.isAdicComplete_span_p, ?_⟩
  exact FrobeniusSumApproximation.isPBasis_quotient_of_monomial_eq_weight p red s t hB.maxl hB.dim hB.complete hB.red_surj hB.red_ker hB.pbasis
    (mem_nonZeroDivisors_of_ne_zero hB.p_ne_zero) (Fin.append s t) (FrobeniusSumApproximation.exponentsAppendEquiv p e m)
    (FrobeniusSumApproximation.monomial_append _ p s t)

theorem isPBasisPair_of_isCohenRing {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {O : Type u} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (hC : IsCohenRing p κ O) (red : O →+* κ) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = maximalIdeal O) {e : ℕ} (s : Fin e → O) (hpb : IsPBasis p (fun i => red (s i))) :
    IsPBasisPair p s := by
  have hmaxl : maximalIdeal O = Ideal.span (insert (p : O) (Set.range (Fin.elim0 : Fin 0 → O))) := by
    rw [Set.range_eq_empty]; simpa using hC.maxl
  have hdim : ringKrullDim O = ((0 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one]; rfl
  have hp0 : (p : O) ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field O
    rw [hC.maxl, h, Ideal.span_singleton_eq_bot]
  refine ⟨fun a b hab => mul_left_cancel₀ hp0 hab, hC.maxl ▸ hC.complete, ?_⟩
  exact FrobeniusSumApproximation.isPBasis_quotient_of_monomial_eq_weight p red s (Fin.elim0 : Fin 0 → O) hmaxl hdim hC.complete hsurj hker hpb
    (mem_nonZeroDivisors_of_ne_zero hp0) s (FrobeniusSumApproximation.exponentsProdEmptyEquiv p e) (fun α => by simp [FrobeniusSumApproximation.weight, FrobeniusSumApproximation.exponentsProdEmptyEquiv, NilpotentLifting.monomial])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
