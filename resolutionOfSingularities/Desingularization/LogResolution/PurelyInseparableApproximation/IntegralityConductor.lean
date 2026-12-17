import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.NoetherNormalization.WeightedMonomialSpan
import Desingularization.LogResolution.PurelyInseparableApproximation.NormContracting
import Desingularization.LogResolution.PurelyInseparableApproximation.TranscendentalAdjoin
universe u

namespace Desingularization.LogResolution.DeckTransformations.NormContracting

variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] (A₀ : Subalgebra κ A) {N : ℕ}

theorem isIntegral_smul (c : κ) {x : A} (h : IsIntegral A₀ x) : IsIntegral A₀ (c • x) := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply κ A₀ A]
  exact isIntegral_algebraMap.mul h

theorem isIntegral_of_mem {x : A} (hx : x ∈ A₀) : IsIntegral A₀ x :=
  isIntegral_algebraMap (R := A₀) (A := A) (x := ⟨x, hx⟩)

theorem isIntegral_map_algEquiv (g : A ≃ₐ[κ] A) (hg : ∀ x ∈ A₀, g x ∈ A₀) {x : A} (h : IsIntegral A₀ x) :
    IsIntegral A₀ (g x) := by
  let φ : A₀ →+* A₀ :=
    { toFun := fun y => ⟨g y, hg y y.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  exact IsIntegral.map_of_comp_eq φ g.toAlgHom.toRingHom (RingHom.ext fun y => rfl) h

theorem isIntegral_mul_of_mem_span {S : Set A} {y x : A} (hx : x ∈ Submodule.span κ S)
    (h : ∀ z ∈ S, IsIntegral A₀ (z * y)) : IsIntegral A₀ (x * y) := by
  induction hx using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simpa using (isIntegral_zero : IsIntegral A₀ (0 : A))
  | add z w _ _ hz hw => rw [add_mul]; exact hz.add hw
  | smul c z _ hz => rw [smul_mul_assoc]; exact isIntegral_smul A₀ c hz

def integralityConductor (a : Fin N → A) : Submodule κ A where
  carrier := {d | d ∈ A₀ ∧ ∀ s, IsIntegral A₀ (a s * d)}
  zero_mem' := ⟨A₀.zero_mem, fun s => by simpa using (isIntegral_zero : IsIntegral A₀ (0 : A))⟩
  add_mem' := fun hx hy => ⟨A₀.add_mem hx.1 hy.1, fun s => by
    rw [mul_add]; exact (hx.2 s).add (hy.2 s)⟩
  smul_mem' := fun c x hx => ⟨A₀.smul_mem hx.1 c, fun s => by
    rw [mul_smul_comm]; exact isIntegral_smul A₀ c (hx.2 s)⟩

theorem map_mem_integralityConductor (a : Fin N → A) (g : A ≃ₐ[κ] A) (hg : ∀ x ∈ A₀, g x ∈ A₀)
    (hgs : ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) {d : A}
    (hd : d ∈ integralityConductor A₀ a) : g d ∈ integralityConductor A₀ a := by
  refine ⟨hg d hd.1, fun s => ?_⟩
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    have e : a s * g d = g (a s * d) - (g (a s) - a s) * g d := by rw [map_mul]; ring
    rw [e]
    refine (isIntegral_map_algEquiv A₀ g hg (hd.2 s)).sub (isIntegral_mul_of_mem_span A₀ (hgs s) ?_)
    rintro _ ⟨s', hs', rfl⟩
    exact ih s' hs'

end Desingularization.LogResolution.DeckTransformations.NormContracting

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.NormContracting Desingularization.FiniteGeneration.WeightedMonomialSpan

theorem finiteOfUnipotentAction : FiniteOfUnipotentAction.{u} := by
  intro κ A _ _ _ _ Γ N a A₀ hadj hgen hfix hA₀ halg
  classical
  have hst : ∀ g ∈ (Γ : Set (A ≃ₐ[κ] A)), ∀ x ∈ integralityConductor A₀ a, g x ∈ integralityConductor A₀ a :=
    fun g hg x hx => map_mem_integralityConductor A₀ a g (hA₀ g hg) (hgen g hg) hx
  have hne : ∃ d ∈ integralityConductor A₀ a, d ≠ 0 := by
    choose y hy0 hyi using fun s => (halg (a s)).exists_integral_multiple
    refine ⟨∏ s, (y s : A), ⟨A₀.prod_mem fun s _ => (y s).2, fun s => ?_⟩, ?_⟩
    · rw [← Finset.mul_prod_erase Finset.univ (fun t => (y t : A)) (Finset.mem_univ s), ← mul_assoc]
      have e : a s * (y s : A) = y s • a s := by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rw [e]
      exact (hyi s).mul (isIntegral_of_mem A₀ (A₀.prod_mem fun t _ => (y t).2))
    · exact Finset.prod_ne_zero_iff.mpr fun s _ => by simpa using hy0 s
  obtain ⟨d, hd, hd0, hfixd⟩ := Desingularization.FiniteGeneration.WeightedMonomialSpan.exists_ne_zero_forall_eq_of_invariant_submodule a Γ (fun g hg => hgen g hg) hadj _ hne hst
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (hfix _ hfixd)
  have hc : c ≠ 0 := by rintro rfl; simp at hd0
  have hint : ∀ s, IsIntegral A₀ (a s) := fun s => by
    have := (hd.2 s).mul (isIntegral_of_mem A₀ (A₀.algebraMap_mem c⁻¹))
    rwa [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one] at this
  have hadj' : Algebra.adjoin A₀ (Set.range a) = ⊤ := by
    rw [eq_top_iff]; intro x hxt; clear hxt
    have hx : x ∈ Algebra.adjoin κ (Set.range a) := hadj ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply κ A₀ A]; exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have fg := fg_adjoin_of_finite (Set.finite_range a) (by rintro _ ⟨s, rfl⟩; exact hint s)
  rw [hadj', Algebra.top_toSubmodule] at fg
  exact ⟨fg⟩

theorem existsNormOneRetraction : ExistsNormOneRetraction.{u} := by
  intro E _ _ K' hK
  have h1 : (1 : E) ≠ 0 := one_ne_zero
  let p₀ : E →ₗ.[K'] K' := LinearPMap.mkSpanSingleton (K := K') (1 : E) (1 : K') h1
  have hp₀ : ∀ c : K', ∀ h, p₀ ⟨c • (1 : E), h⟩ = c := by
    intro c h; rw [LinearPMap.mkSpanSingleton'_apply]; simp
  have hc₀ : NormContracting.IsNormContracting K' p₀ := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [hp₀ c hz]
    show ‖(c : E)‖ ≤ ‖c • (1 : E)‖
    rw [Algebra.smul_def, mul_one]; exact le_rfl
  obtain ⟨q, hpq, hq⟩ := zorn_le_nonempty₀ {f : E →ₗ.[K'] K' | NormContracting.IsNormContracting K' f}
    (fun c hcs hch y hy => NormContracting.exists_upperBound_isNormContracting K' c hcs hch y hy) p₀ hc₀
  have htop : q.domain = ⊤ := by
    by_contra hne
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hne)
    obtain ⟨t, ht⟩ := NormContracting.exists_norm_sub_le_of_sphericallyComplete K' hK q hq.1 x
    have hc := NormContracting.isNormContracting_supSpanSingleton K' q hq.1 x hx t ht
    have hle : q ≤ q.supSpanSingleton x t hx := LinearPMap.left_le_sup _ _ _
    exact hx ((hq.2 hc hle).1 (show x ∈ (q.supSpanSingleton x t hx).domain from
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  refine ⟨q.toFun.comp (LinearEquiv.ofTop _ htop).symm.toLinearMap, fun c => ?_, fun x => ?_⟩
  · show q ((LinearEquiv.ofTop _ htop).symm (c : E)) = c
    rw [LinearEquiv.ofTop_symm_apply]
    have hmem : c • (1 : E) ∈ p₀.domain := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    rw [← hpq.2 (x := ⟨c • (1 : E), hmem⟩) (y := ⟨(c : E), by rw [htop]; trivial⟩)
      (by show c • (1 : E) = (c : E); rw [Algebra.smul_def, mul_one]; rfl), hp₀]
  · exact hq.1 ((LinearEquiv.ofTop _ htop).symm x)

theorem radicialMemFrobeniusAdjoinIsConstant {p : ℕ} [Fact p.Prime] : RadicialMemFrobeniusAdjoinIsConstant.{u} p := by
  intro k₀ A _ _ _ _ _ x hx hall
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k₀ A).injective p
  by_contra hxb
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k₀ A
  let β : Fin s.card → A := fun i => (s.equivFin.symm i : A)
  obtain ⟨e, he⟩ := hx
  obtain ⟨M, hM⟩ := NormContracting.exists_not_mem_sup_adjoin_range_pow_pow x s.card ⊥ ⟨e, he⟩ hxb β
  apply hM
  have key : ∀ a : A, a ^ p ^ M ∈ (⊥ : IntermediateField k₀ A) ⊔
      IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ M) := by
    intro a
    have ha : a ∈ IntermediateField.adjoin k₀ (s : Set A) := hs ▸ IntermediateField.mem_top
    induction ha using IntermediateField.adjoin_induction with
    | mem y hy =>
      apply (le_sup_right : IntermediateField.adjoin k₀ (Set.range fun i => β i ^ p ^ M) ≤ _)
      apply IntermediateField.subset_adjoin
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [β]⟩
    | algebraMap c => rw [← map_pow]; exact IntermediateField.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [add_pow_char_pow]; exact add_mem hy hz
    | inv y _ hy => rw [inv_pow]; exact inv_mem hy
    | mul y z _ _ hy hz => rw [mul_pow]; exact mul_mem hy hz
  exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨a, rfl⟩; exact key a)) (hall M)

end Desingularization.LogResolution.DeckTransformations
