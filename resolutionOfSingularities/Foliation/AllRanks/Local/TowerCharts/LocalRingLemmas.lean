import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Local.TowerCharts.IntegralPartLocalNormal
import Foliation.AllRanks.Local.TowerCharts.ChartConclusionPartsWithoutDensity
import Foliation.AllRanks.Local.Slicing.BoundaryRegularLocal
import Foliation.AllRanks.Local.Slicing.KummerStandardEtale
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts

theorem _root_.Foliation.AllRanks.Local.TowerCharts.henselianLocalRing_dualNumber (K : Type*) [Field K] : HenselianLocalRing (DualNumber K) where
  is_henselian f _ a₀ h₁ h₂ := by
    obtain ⟨u, hu⟩ := h₂
    have hsq : ∀ x ∈ maximalIdeal (DualNumber K), x ^ 2 = 0 := by
      intro x hx
      rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.mem_span_singleton'] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [mul_pow, sq DualNumber.eps, DualNumber.eps_mul_eps, mul_zero]
    have hm : -(f.eval a₀ * ↑u⁻¹) ∈ maximalIdeal (DualNumber K) :=
      (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ h₁)
    refine ⟨a₀ + -(f.eval a₀ * ↑u⁻¹), ?_, ?_⟩
    · obtain ⟨c, hc⟩ := Polynomial.binomExpansion f a₀ (-(f.eval a₀ * ↑u⁻¹))
      rw [Polynomial.IsRoot, hc, hsq _ hm, mul_zero, add_zero, ← hu]
      have : (↑u : DualNumber K) * -(Polynomial.eval a₀ f * ↑u⁻¹) = - Polynomial.eval a₀ f := by
        rw [mul_neg, mul_comm (Polynomial.eval a₀ f), ← mul_assoc, Units.mul_inv, one_mul]
      rw [this, add_neg_cancel]
    · rw [add_sub_cancel_left]; exact hm

theorem _root_.Foliation.AllRanks.Local.TowerCharts.isHenselizationAtOrigin_vars_independent_mod_sq {k E : Type u} [Field k] [Field E] [Algebra k E] {κ : IntermediateField k E}
    {R : Subalgebra k E} {V : Type*} [Fintype V] [DecidableEq V] {y : V → R} (h : IsHenselizationAtOrigin κ R y)
    [IsLocalRing R] (c : V → R) (hc : ∑ v, c v * y v ∈ maximalIdeal R ^ 2) (v : V) : c v ∈ maximalIdeal R := by
  obtain ⟨_, _, _, hspan, hUP⟩ := h
  have := henselianLocalRing_dualNumber κ
  let b : V → DualNumber κ := fun w => if w = v then DualNumber.eps else 0
  have hb : ∀ w, b w ∈ maximalIdeal (DualNumber κ) := by
    intro w
    simp only [b]
    split_ifs
    · rw [DualNumber.maximalIdeal_eq_span_singleton_eps]; exact Ideal.subset_span rfl
    · exact zero_mem _
  obtain ⟨ψ, ⟨-, hψy⟩, -⟩ := hUP (DualNumber κ) b hb
  have hmap : (maximalIdeal R).map ψ ≤ maximalIdeal (DualNumber κ) := by
    rw [← hspan, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [hψy]; exact hb w
  have hsq : (maximalIdeal R ^ 2).map ψ = ⊥ := by
    rw [Ideal.map_pow, eq_bot_iff]
    refine (Ideal.pow_right_mono hmap 2).trans ?_
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps,
      Ideal.span_singleton_eq_bot.2 rfl]
  have h0 : ψ (∑ w, c w * y w) = 0 := by
    have := Ideal.mem_map_of_mem ψ hc
    rw [hsq] at this; exact this
  rw [RingHom.map_finsetSum] at h0
  simp only [RingHom.map_mul, hψy, b, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
  by_contra hcv
  have hu : IsUnit (c v) := by
    by_contra hnu; exact hcv ((mem_maximalIdeal _).2 hnu)
  obtain ⟨w, hw⟩ := (hu.map ψ).exists_left_inv
  have : DualNumber.eps = (w * ψ (c v)) * DualNumber.eps := by rw [hw, one_mul]
  rw [mul_assoc, h0, mul_zero] at this
  have h1 := congrArg TrivSqZeroExt.snd this
  rw [DualNumber.snd_eps] at h1
  exact one_ne_zero h1

theorem _root_.Foliation.AllRanks.Local.TowerCharts.isNoetherianRing_of_comap_map_le {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) [IsNoetherianRing B]
    (h : ∀ I : Ideal A, (I.map f).comap f ≤ I) : IsNoetherianRing A := by
  rw [isNoetherianRing_iff, isNoetherian_iff']
  have hB : WellFoundedGT (Ideal B) := by
    have := (isNoetherian_iff' (R := B) (M := B)).1 (isNoetherianRing_iff.1 inferInstance)
    exact this
  have hsm : StrictMono (fun I : Ideal A => I.map f) := by
    intro I J hIJ
    refine lt_of_le_of_ne (Ideal.map_mono hIJ.le) fun he => hIJ.ne ?_
    refine le_antisymm hIJ.le ?_
    calc J ≤ (J.map f).comap f := Ideal.le_comap_map
      _ = (I.map f).comap f := by simp only at he; rw [he]
      _ ≤ I := h I
  exact hsm.wellFoundedGT

theorem _root_.Foliation.AllRanks.Local.TowerCharts.normal_of_isAlgClosed_of_isAlgebraic (K E : Type*) [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    [Algebra.IsAlgebraic K E] : Normal K E :=
  Normal.mk (fun x => IsAlgClosed.splits _)

section Bdy
variable {R R' : Type*} [CommRing R] [CommRing R']

theorem _root_.Foliation.AllRanks.Local.TowerCharts.isPartOfRegularSystem_ringEquiv_unit_mul [IsRegularLocalRing R] [IsRegularLocalRing R'] (e : R ≃+* R') {r : ℕ}
    (nb : Fin r → R) (hnb : CodimOne.Local.Statement.IsPartOfRegularSystem nb) (u : Fin r → R') (hu : ∀ i, IsUnit (u i)) :
    CodimOne.Local.Statement.IsPartOfRegularSystem (fun i => u i * e (nb i)) := by
  rw [Slicing.isPartOfRegularSystem_iff] at hnb ⊢
  obtain ⟨hm, hind⟩ := hnb
  have hloc : IsLocalHom (e : R →+* R') := inferInstance
  have hloc' : IsLocalHom (e.symm : R' →+* R) := inferInstance
  refine ⟨fun i => Ideal.mul_mem_left _ _ (map_nonunit (e : R →+* R') _ (hm i)), ?_⟩
  intro c hc i
  have h1 : e.symm (∑ j, c j * (u j * e (nb j))) ∈ maximalIdeal R ^ 2 := by
    have := Ideal.mem_map_of_mem (e.symm : R' →+* R) hc
    rw [Ideal.map_pow] at this
    refine Ideal.pow_right_mono ?_ 2 this
    exact (Ideal.map_le_iff_le_comap).2 fun x hx => map_nonunit (e.symm : R' →+* R) x hx
  have h2 : e.symm (∑ j, c j * (u j * e (nb j))) = ∑ j, e.symm (c j * u j) * nb j := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_mul, RingEquiv.symm_apply_apply, mul_assoc]
  rw [h2] at h1
  have h3 := hind _ h1 i
  have h4 : c i * u i ∈ maximalIdeal R' := by
    have := map_nonunit (e : R →+* R') _ h3
    simpa using this
  rcases (IsLocalRing.mem_maximalIdeal _).1 h4 |> fun h => h with h5
  by_contra hci
  exact h5 (((IsLocalRing.notMem_maximalIdeal.1 hci)).mul (hu i))

end Bdy

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
