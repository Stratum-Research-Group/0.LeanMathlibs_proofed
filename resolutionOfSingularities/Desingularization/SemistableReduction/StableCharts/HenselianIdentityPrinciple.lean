import Desingularization.SemistableReduction.StableCharts.JacobianEtaleLift
import Desingularization.HenselianFunctions.HenselOverconvergence
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace HenselEtaleLift
open Desingularization.HenselianFunctions.HenselLemma

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

noncomputable abbrev closedUnitBall (F : Type u) [NormedField F] [IsUltrametricDist F] : Subring F :=
  (NormedField.valuation (K := F)).integer

noncomputable abbrev openUnitBall (F : Type u) [NormedField F] [IsUltrametricDist F] : Ideal (closedUnitBall F) :=
  Desingularization.HenselianFunctions.HenselLemma.integerMaximalIdeal (NormedField.valuation (K := F))

theorem mem_closedUnitBall_iff_norm_le_one {x : F} : x ∈ closedUnitBall F ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem mem_openUnitBall_iff_norm_lt_one {x : closedUnitBall F} : x ∈ openUnitBall F ↔ ‖(x : F)‖ < 1 := Iff.rfl

theorem one_notMem_openUnitBall : (1 : closedUnitBall F) ∉ openUnitBall F := by simp [mem_openUnitBall_iff_norm_lt_one]

theorem isUnit_of_isUnit_residue {x : closedUnitBall F} (h : IsUnit (Ideal.Quotient.mk (openUnitBall F) x)) : IsUnit x := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  by_contra hne
  have hx : x ∈ openUnitBall F := lt_of_le_of_ne x.2 hne
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, isUnit_zero_iff] at h
  exact one_notMem_openUnitBall (Ideal.Quotient.eq_zero_iff_mem.1 h.symm)

variable {A : Type u} [CommRing A] {I : Ideal A}

theorem exists_closedUnitBall_lift_of_isHenselSolution (p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (y : Fin p.m → F) (hy : p.IsHenselSolution π y) :
    ∃ (φ : MvPolynomial (Fin p.m) A →+* closedUnitBall F) (πb : A ⧸ I →+* closedUnitBall F ⧸ openUnitBall F),
      (∀ q, (φ q : F) = eval₂ π y q) ∧
      ∀ q, Ideal.Quotient.mk _ (φ q) = πb (Ideal.Quotient.mk I (aeval p.y₀ q)) := by
  let πO : A →+* closedUnitBall F := π.codRestrict (closedUnitBall F) fun a => hπ.1 a
  have hyO : ∀ i, y i ∈ closedUnitBall F := fun i => by
    have := IsUltrametricDist.norm_add_le_max (y i - π (p.y₀ i)) (π (p.y₀ i))
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hy.2 i).le (hπ.1 _))
  let yO : Fin p.m → closedUnitBall F := fun i => ⟨y i, hyO i⟩
  let πb : A ⧸ I →+* closedUnitBall F ⧸ openUnitBall F := Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp πO)
    fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (hπ.2 a ha)
  refine ⟨eval₂Hom πO yO, πb, fun q => ?_, fun q => ?_⟩
  · exact eval₂_comp_left (closedUnitBall F).subtype πO yO q
  · induction q using MvPolynomial.induction_on with
    | C a => simp [πb]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X q k hq =>
      simp only [map_mul, hq, eval₂Hom_X', aeval_X]
      congr 1
      exact Ideal.Quotient.eq.2 (hy.2 k)

end HenselEtaleLift
open Desingularization.SemistableReduction.FormalFlows.HenselEtaleLift

theorem henselianFunctionIdentityPrinciple_of_closureProperties (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) : Desingularization.HenselianFunctions.IsTrueForAlgClosedUltrametric.{u} Desingularization.HenselianFunctions.HenselianFunctionIdentityPrinciple := by
  intro A _ F _ _ _ _ I _ _ hI f ⟨a₀, p, z, _, hf⟩ π₀ hπ₀ hinj h0 π hπ
  have hex : Desingularization.HenselianFunctions.ExistsUniqueHenselSolution A F I := hB.1 A F I
  obtain ⟨E, _, _, ι, _, hlift, hext⟩ := exists_etale_lift_of_isUnit_jacobianDet p.G
  let ρ₀ : MvPolynomial (Fin p.m) A →+* A ⧸ I := (Ideal.Quotient.mk I).comp (aeval p.y₀).toRingHom
  have hρ₀ : ∀ q, ρ₀ q = Ideal.Quotient.mk I (aeval p.y₀ q) := fun _ => rfl
  have hu : IsUnit (ρ₀ (jacobianDet p.G)) := by
    obtain ⟨u, hu⟩ := p.hJ
    rw [hρ₀, aeval_jacobianDet]
    refine IsUnit.of_mul_eq_one_right (Ideal.Quotient.mk I u) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq.2 hu
  obtain ⟨ρ, hρ⟩ := hlift _ ρ₀ (fun i => Ideal.Quotient.eq_zero_iff_mem.2 (p.hG i)) hu
  have key : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃ (χ : E →+* closedUnitBall F) (πb : A ⧸ I →+* closedUnitBall F ⧸ openUnitBall F),
      (∀ a, (χ (algebraMap A E a) : F) = π a) ∧ (χ (ι z) : F) = f π ∧
      ∀ x, Ideal.Quotient.mk _ (χ x) = πb (ρ x) := by
    intro π hπ
    obtain ⟨y, hy, -⟩ := hex p π hπ
    obtain ⟨φ, πb, h1, h2⟩ := exists_closedUnitBall_lift_of_isHenselSolution p π hπ y hy
    obtain ⟨χ, hχ⟩ := hlift _ φ (fun i => Subtype.ext (by rw [h1, hy.1]; rfl))
      (isUnit_of_isUnit_residue (by rw [h2, ← hρ₀]; exact hu.map πb))
    refine ⟨χ, πb, fun a => ?_, by rw [hχ, h1, hf π hπ y hy], fun x => ?_⟩
    · rw [← ι.commutes, hχ, h1, algebraMap_eq, eval₂_C]
    · exact DFunLike.congr_fun (hext _ ((Ideal.Quotient.mk _).comp χ) (πb.comp ρ) fun q => by
        simp only [RingHom.comp_apply, hχ, hρ, h2, hρ₀]) x
  obtain ⟨χ₀, πb₀, a1, a2, a3⟩ := key π₀ hπ₀
  obtain ⟨χ, πb, -, b2, b3⟩ := key π hπ
  obtain ⟨ε, n, hε, e0, ez⟩ := exists_isIdempotentElem_pow_mul_one_sub_eq_zero (A := A) ((closedUnitBall F).subtype.comp χ₀)
    (by have : ⇑(((closedUnitBall F).subtype.comp χ₀).comp (algebraMap A E)) = π₀ := funext a1
        rw [this]; exact hinj) (ι z) (a2.trans h0)
  have e0' : χ₀ ε = 0 := Subtype.ext e0
  have hρε : ρ ε = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hε.map ρ) with h | h
    · exact h
    · have := a3 ε
      rw [e0', h, map_one, map_zero] at this
      exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 this.symm) one_notMem_openUnitBall
  have hχε : χ ε = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (hε.map χ) with h | h
    · exact h
    · have := b3 ε
      rw [h, hρε, map_zero] at this
      exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 this) one_notMem_openUnitBall
  have := congrArg χ ez
  rw [map_mul, map_sub, hχε, map_one, sub_zero, mul_one, map_pow, map_zero] at this
  rw [← b2, eq_zero_of_pow_eq_zero this]
  rfl

end Desingularization.SemistableReduction.FormalFlows
