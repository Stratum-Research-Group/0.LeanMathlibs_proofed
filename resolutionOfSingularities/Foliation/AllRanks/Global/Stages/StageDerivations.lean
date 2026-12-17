import Foliation.AllRanks.Global.Stages.StageSystemAssembly
import Foliation.AllRanks.Global.Stages.DerivationOfStableKernel
import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicDerivationsExtended

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_stage_action_on_base {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (hA : IsPresentationAction δ D0)
    (pi : Ideal A) (b : Fin n → B) (jB : B →+* E) (D : StageDatum E A n) (hS : D.IsStage D0 pi b jB) :
    ∃ γ : Fin D.Δ.rank → Fin ρ → E, ∀ l (x : A),
      D.π (D.Δ.derivation l (D.σ0 (MvPolynomial.C x))) = ∑ a, γ l a * jB (algebraMap A B (δ a x)) := by
  classical
  obtain ⟨-, ⟨hr, g, -, hg⟩, -, hsp, -, hcomp, -⟩ := hS
  let lift : Localization.Away D.rootProduct →+* E :=
    IsLocalization.Away.lift D.rootProduct (g := D.π) (isUnit_iff_ne_zero.mpr hsp)
  have hlift : ∀ m, lift (algebraMap D.M (Localization.Away D.rootProduct) m) = D.π m := fun m =>
    IsLocalization.lift_eq _ m
  have hπσ : ∀ f, D.π (D.σ0 f) = jB (MvPolynomial.aeval b f) := fun f => congrArg (fun φ => φ f) hcomp
  refine ⟨fun l a => lift (g (Fin.cast hr l) (Fin.castAdd n a)), fun l x => ?_⟩
  have h1 := congrArg lift (hg (Fin.cast hr l) (MvPolynomial.C x))
  simp only [map_sum, map_mul, hlift] at h1
  have hl : Fin.cast hr.symm (Fin.cast hr l) = l := by ext; simp
  rw [hl] at h1
  rw [h1, Fin.sum_univ_add]
  have h0 : ∀ j : Fin n, D.π (D.σ0 (D0 (Fin.natAdd ρ j) (MvPolynomial.C x))) = 0 := by
    intro j; rw [hA.2.2.1 j x, map_zero, map_zero]
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hA.1 a x, hπσ, MvPolynomial.aeval_C]

theorem exists_induced_derivation_of_stage [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    {A B : Subalgebra k E} (hAB : A ≤ B) {ρ n : ℕ} (δ : Fin ρ → IntDerivation A) (θ : Fin ρ → Derivation k E E)
    (hδθ : ∀ a (x : A), ((δ a x : A) : E) = θ a x)
    (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (hA : IsPresentationAction δ D0) (pi : Ideal A) (b : Fin n → B)
    (D : StageDatum E A n) (hS : letI := algebraOfLe hAB; D.IsStage D0 pi b B.val.toRingHom)
    (hKD : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range D.π))) (hKA : K ≤ InvariantIdeals.fractionFieldIn A)
    (η : Fin D.Δ.rank → D.M) (hη : ∀ f ∈ RingHom.ker D.π, D.Δ.action η f ∈ RingHom.ker D.π) :
    ∃ t : Derivation k E E, (∀ m, t (D.π m) = D.π (D.Δ.action η m)) ∧ ∃ c : Fin ρ → E, t = ∑ a, c a • θ a := by
  classical
  letI := algebraOfLe hAB
  obtain ⟨γ, hγ⟩ := exists_stage_action_on_base δ D0 hA pi b B.val.toRingHom D hS
  have hj : ∀ y : A, (B.val.toRingHom) (algebraMap A B y) = (y : E) := fun _ => rfl
  have hcomp : ∀ f, D.π (D.σ0 f) = B.val.toRingHom (MvPolynomial.aeval b f) :=
    fun f => congrArg (fun φ => φ f) hS.2.2.2.2.2.1
  have hπC : ∀ x : A, D.π (D.σ0 (MvPolynomial.C x)) = (x : E) := by
    intro x; rw [hcomp, MvPolynomial.aeval_C]; rfl
  have hact : ∀ m, D.π (D.Δ.action η m) = ∑ l, D.π (η l) * D.π (D.Δ.derivation l m) := by
    intro m; unfold DerivationDatum.action; rw [map_sum]; simp only [map_mul]
  have hDA : ∀ x : A, D.π (D.Δ.action η (D.σ0 (MvPolynomial.C x))) =
      ∑ a, (∑ l, D.π (η l) * γ l a) * θ a x := by
    intro x
    rw [hact]
    simp only [hγ, hj, hδθ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
  have hk : ∀ r : k, ∃ m, D.π m = algebraMap k E r := fun r =>
    ⟨D.σ0 (MvPolynomial.C (algebraMap k A r)), by rw [hπC]; rfl⟩
  have hadd : ∀ a b, D.Δ.action η (a + b) = D.Δ.action η a + D.Δ.action η b := by
    intro a b; unfold DerivationDatum.action; simp [mul_add, Finset.sum_add_distrib]
  have hmul : ∀ a b, D.Δ.action η (a * b) = a * D.Δ.action η b + b * D.Δ.action η a := by
    intro a b; unfold DerivationDatum.action
    simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hker : ∀ f, D.π f = 0 → D.π (D.Δ.action η f) = 0 := fun f hf => hη f hf
  have hkill : ∀ (r : k) (m : D.M), D.π m = algebraMap k E r → D.π (D.Δ.action η m) = 0 := by
    intro r m hm
    set c := D.σ0 (MvPolynomial.C (algebraMap k A r))
    have hc : D.π c = algebraMap k E r := by rw [hπC]; rfl
    have hsub : D.Δ.action η (m - c) = D.Δ.action η m - D.Δ.action η c := by
      have h := hadd (m - c) c
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have h0 := hker (m - c) (by rw [map_sub, hm, hc, sub_self])
    rw [hsub, map_sub, sub_eq_zero] at h0
    rw [h0, hDA]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : θ a ((algebraMap k A r : A) : E) = 0 := by
      show θ a (algebraMap k E r) = 0
      exact Derivation.map_algebraMap _ _
    rw [this, mul_zero]
  obtain ⟨t, ht⟩ := exists_derivation_of_ker_stable K hK D.π hk hKD (D.Δ.action η) hadd hmul hker hkill
  refine ⟨t, ht, fun a => ∑ l, D.π (η l) * γ l a, ?_⟩
  refine InvariantIdeals.derivation_ext_of_agree_on_chart K hK A hKA _ _ (fun x hx => ?_)
  rw [InvariantIdeals.derivation_finsetSum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have e : x = D.π (D.σ0 (MvPolynomial.C (⟨x, hx⟩ : A))) := (hπC ⟨x, hx⟩).symm
  rw [e, ht, hDA, ← e]

end Foliation.AllRanks.Global.Stages
