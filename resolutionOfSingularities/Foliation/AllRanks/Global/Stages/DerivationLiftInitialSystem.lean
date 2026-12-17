import Foliation.AllRanks.Global.Stages.DerivationsPreserveCharts
import Foliation.AllRanks.Global.Stages.InitialStageSystem

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

universe u

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem presentationDatum_act_eq_sum {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (cT : Fin ρ → Fin ρ → Fin ρ → A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A)) (b : Fin n → B)
    (Th : Fin (ρ + n) → MvPolynomial (Fin n) A) (f : MvPolynomial (Fin n) A) :
    (presentationDatum cT D0 b).action Th f = ∑ i : Fin (ρ + n), Th i * D0 i f := rfl

theorem exists_derivationLift_presentationDatum {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {ρ n : ℕ}
    (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A))
    (hact : IsPresentationAction δ D0) (b : Fin n → B) (hsurj : Function.Surjective (MvPolynomial.aeval (R := A) b))
    (jB : B →+* E) (hinj : Function.Injective jB) (θ : Derivation k E E) (e : Fin ρ → B)
    (he : ∀ x : A, θ (jB (algebraMap A B x)) = ∑ a, jB (e a) * jB (algebraMap A B (δ a x)))
    (e' : Fin n → B) (he' : ∀ j, θ (jB (b j)) = jB (e' j)) :
    ∃ Th : Fin (ρ + n) → MvPolynomial (Fin n) A,
      (∀ m, jB (MvPolynomial.aeval b ((presentationDatum cT D0 b).action Th m)) = θ (jB (MvPolynomial.aeval b m))) ∧
      ∀ f ∈ presentationKer (A := A) b, (presentationDatum cT D0 b).action Th f ∈ presentationKer (A := A) b := by
  classical
  choose lift hlift using hsurj
  let Th : Fin (ρ + n) → MvPolynomial (Fin n) A := Fin.addCases (fun a => lift (e a)) (fun j => lift (e' j))
  have key : ∀ m, jB (MvPolynomial.aeval b ((presentationDatum cT D0 b).action Th m)) = θ (jB (MvPolynomial.aeval b m)) := by
    intro m
    induction m using MvPolynomial.induction_on with
    | C x =>
      rw [presentationDatum_act_eq_sum, Fin.sum_univ_add]
      simp only [Th, Fin.addCases_left, Fin.addCases_right, hact.1, hact.2.2.1, mul_zero,
        Finset.sum_const_zero, add_zero, map_sum, map_mul, hlift, MvPolynomial.aeval_C]
      rw [he x]
    | add p q hp hq =>
      rw [presentationDatum_act_eq_sum] at hp hq ⊢
      rw [Finset.sum_congr rfl (fun i _ => by rw [map_add, mul_add]), Finset.sum_add_distrib, map_add, map_add,
        hp, hq, map_add, map_add, map_add]
    | mul_X p j hp =>
      have hmul := TypeZero.act_mul_right (presentationDatum cT D0 b) Th p (X j)
      rw [hmul]
      have hX : (presentationDatum cT D0 b).action Th (X j) = lift (e' j) := by
        rw [presentationDatum_act_eq_sum, Fin.sum_univ_add]
        simp only [Th, Fin.addCases_left, Fin.addCases_right, hact.2.1, hact.2.2.2, mul_zero,
          Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hX, map_add, map_mul, map_mul, hlift, map_add, map_mul, map_mul, hp, map_mul, map_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.aeval_X, he' j]
  refine ⟨Th, key, fun f hf => ?_⟩
  have hf0 : MvPolynomial.aeval (R := A) b f = 0 := hf
  show MvPolynomial.aeval (R := A) b _ = 0
  apply hinj
  rw [key f, hf0, map_zero, map_zero]

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def TangentOnChartCombinationOfBasis (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) : Prop :=
  ∀ c, ∀ θ ∈ foliationLogTangent K F X π (CS.chart c), ∃ e : Fin ρ → CS.chart c, ∀ x : CS.admissibleCover c,
    θ (x : E) = ∑ a, (e a : E) * ((P.δ c a x : CS.admissibleCover c) : E)

theorem exists_derivationLift_on_chart (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (hP : P.IsPresentation K F X π)
    (h1 : TangentOnChartCombinationOfBasis K F X π P) (c : CS.ι) (θ : Derivation k E E) (hθ : θ ∈ foliationLogTangent K F X π (CS.chart c)) :
    letI := algebraOfLe (P.base_le c)
    ∃ Th : Fin (ρ + n) → MvPolynomial (Fin n) (CS.admissibleCover c),
      (∀ m, (CS.chart c).val.toRingHom (MvPolynomial.aeval (P.generators c) ((presentationDatum (P.structConst c) (P.polyAction c) (P.generators c)).action Th m)) =
        θ ((CS.chart c).val.toRingHom (MvPolynomial.aeval (P.generators c) m))) ∧
      ∀ f ∈ presentationKer (A := CS.admissibleCover c) (P.generators c), (presentationDatum (P.structConst c) (P.polyAction c) (P.generators c)).action Th f ∈ presentationKer (A := CS.admissibleCover c) (P.generators c) := by
  letI := algebraOfLe (P.base_le c)
  obtain ⟨hpair, hact, -, -⟩ := hP c
  obtain ⟨e, he⟩ := h1 c θ hθ
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := CS.admissibleCover c) (P.generators c)) := by
    intro y
    have hy : y ∈ Algebra.adjoin (CS.admissibleCover c) (Set.range (P.generators c)) := by rw [hpair.adjoin_eq_top]; trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, hf⟩
  have hθB : ∀ j, θ ((P.generators c j : CS.chart c) : E) ∈ CS.chart c := fun j => hθ.2.1 _ (P.generators c j).2
  exact exists_derivationLift_presentationDatum (P.δ c) (P.structConst c) (P.polyAction c) hact (P.generators c) hsurj (CS.chart c).val.toRingHom Subtype.val_injective θ e
    (fun x => he x) (fun j => ⟨_, hθB j⟩) (fun j => rfl)

theorem hasDerivationLift_initialStageSystem (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K)
    {CS : ChartSystem k E K} {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (hP : P.IsPresentation K F X π)
    (h1 : TangentOnChartCombinationOfBasis K F X π P) : HasDerivationLift K F X π (initialStageSystem K P) :=
  fun c θ hθ => exists_derivationLift_on_chart K F X π P hP h1 c θ hθ

end Foliation.AllRanks.Global.Stages
