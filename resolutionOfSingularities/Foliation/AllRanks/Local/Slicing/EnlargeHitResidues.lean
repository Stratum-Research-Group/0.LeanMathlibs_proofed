import Foliation.AllRanks.Local.Slicing.EnlargeWithPrescribedEval

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Curves.Local.Derivations Polynomial

section Gen

theorem exists_algHom_adjoin_simple {F L K : Type*} [Field F] [Field L] [Field K] [Algebra F L] [Algebra F K]
    (θ : L) (h : IsIntegral F θ) (a : K) (ha : Polynomial.aeval a (minpoly F θ) = 0) :
    ∃ τ : IntermediateField.adjoin F {θ} →ₐ[F] K, τ (IntermediateField.AdjoinSimple.gen F θ) = a := by
  have hm : (minpoly F θ).map (algebraMap F K) ≠ 0 := ((minpoly.monic h).map _).ne_zero
  have hr : a ∈ (minpoly F θ).aroots K := mem_aroots'.2 ⟨hm, ha⟩
  exact ⟨(IntermediateField.algHomAdjoinIntegralEquiv F h).symm ⟨a, hr⟩,
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F h ⟨a, hr⟩⟩

end Gen

section Res

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

variable (Ω) in

abbrev unitBallResidueField : Type u := ResidueField (Algebra.normLeOneValuationSubring Ω)

noncomputable def epsToUnitBall (C : RationalChart D) (hc : C.IsChart) : C.R →+* Algebra.normLeOneValuationSubring Ω :=
  { toFun := fun z => ⟨C.toAmbient z, (Algebra.mem_normLeOneValuationSubring_iff _).2 (hc.norm_toAmbient_le_one _)⟩
    map_one' := Subtype.ext (_root_.map_one C.toAmbient)
    map_mul' := fun a b => Subtype.ext (_root_.map_mul C.toAmbient a b)
    map_zero' := Subtype.ext (_root_.map_zero C.toAmbient)
    map_add' := fun a b => Subtype.ext (_root_.map_add C.toAmbient a b) }

noncomputable def residueEval (C : RationalChart D) (hc : C.IsChart) : C.κ →+* unitBallResidueField Ω :=
  (residue (Algebra.normLeOneValuationSubring Ω)).comp ((epsToUnitBall C hc).comp (coeffFieldToSubringHom hc.isHenselizationAtOrigin.1))

def IsResidueAlgebraic (C : RationalChart D) (hc : C.IsChart) (β : unitBallResidueField Ω) : Prop :=
  ∃ Q : Polynomial C.κ, Q ≠ 0 ∧ Q.eval₂ (residueEval C hc) β = 0

def IsResidueOfEps (C : RationalChart D) (β : unitBallResidueField Ω) : Prop :=
  ∃ c ∈ C.κ, ∃ h : c ∈ C.R, ∃ a : Algebra.normLeOneValuationSubring Ω, (a : Ω) = C.toAmbient ⟨c, h⟩ ∧ residue (Algebra.normLeOneValuationSubring Ω) a = β

theorem residue_normLeOneValuationSubring_eq_iff (a b : Algebra.normLeOneValuationSubring Ω) :
    residue (Algebra.normLeOneValuationSubring Ω) a = residue (Algebra.normLeOneValuationSubring Ω) b ↔ ‖(a : Ω) - (b : Ω)‖ < 1 := by
  rw [← sub_eq_zero, ← _root_.map_sub, residue_eq_zero_iff, Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff]
  rfl

theorem isResidueAlgebraic_of_isFiniteResidueEnlargement {C C₂ : RationalChart D} (hE : IsFiniteResidueEnlargement C C₂) (hc : C.IsChart) (hc₂ : C₂.IsChart) {β : unitBallResidueField Ω}
    (hβ : IsResidueAlgebraic C hc β) : IsResidueAlgebraic C₂ hc₂ β := by
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, ⟨hκ, -⟩, hext⟩ := hE
  obtain ⟨Q, hQ0, hQ⟩ := hβ
  let i : C.κ →+* (enlargeResidueField C κ₂ R₂ hR eps₂).κ := (IntermediateField.inclusion hκ).toRingHom
  refine ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ0, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : (residueEval (enlargeResidueField C κ₂ R₂ hR eps₂) hc₂).comp i = residueEval C hc := by
    ext c
    show residue _ (epsToUnitBall _ hc₂ (coeffFieldToSubringHom hc₂.isHenselizationAtOrigin.1 (i c))) = residue _ (epsToUnitBall C hc (coeffFieldToSubringHom hc.isHenselizationAtOrigin.1 c))
    congr 1
    apply Subtype.ext
    show eps₂ ⟨(c : E), _⟩ = C.toAmbient ⟨(c : E), _⟩
    exact hext ⟨(c : E), hc.isHenselizationAtOrigin.1 _ c.2⟩
  rw [e]; exact hQ

theorem isResidueOfEps_of_isFiniteResidueEnlargement {C C₂ : RationalChart D} (hE : IsFiniteResidueEnlargement C C₂) {β : unitBallResidueField Ω} (hβ : IsResidueOfEps C β) : IsResidueOfEps C₂ β := by
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, ⟨hκ, -⟩, hext⟩ := hE
  obtain ⟨c, hcκ, hcR, a, ha, hres⟩ := hβ
  refine ⟨c, hκ hcκ, hR hcR, a, ?_, hres⟩
  rw [ha]
  exact (hext ⟨c, hcR⟩).symm

theorem isFiniteResidueEnlargement_refl (C : RationalChart D) : IsFiniteResidueEnlargement C C := by
  refine ⟨C.κ, C.R, le_rfl, C.toAmbient, rfl, ⟨le_rfl, ?_⟩, fun z => rfl⟩
  rw [IntermediateField.extendScalars_self]
  infer_instance

theorem eps_inclusion_of_isFiniteResidueEnlargement {C : RationalChart D} {κ₂ : IntermediateField k E} {R₂ : Subalgebra k E} {hR : C.R ≤ R₂}
    {eps₂ : R₂ →ₐ[k] Ω} (h : IsFiniteResidueEnlargement C (enlargeResidueField C κ₂ R₂ hR eps₂)) :
    ∀ z : C.R, eps₂ (Subalgebra.inclusion hR z) = C.toAmbient z := by
  classical
  obtain ⟨κ', R', hR', eps', heq, -, hext'⟩ := h
  intro z
  have h1 := congrArg (fun C₀ : RationalChart D => C₀.epsExtended (z : E)) heq
  have m1 : (z : E) ∈ R₂ := hR z.2
  have m2 : (z : E) ∈ R' := hR' z.2
  exact (dif_pos m1).symm.trans (h1.trans ((dif_pos m2).trans (hext' z)))

theorem isFiniteResidueEnlargement_trans_coeffFieldAdjoin {C C' : RationalChart D} (h1 : IsFiniteResidueEnlargement C C') (T : Finset E)
    (hT : ∀ t ∈ T, IsIntegral C'.κ t) (R : Subalgebra k E) (hR : C'.R ≤ R) (eps : R →ₐ[k] Ω)
    (h2 : IsFiniteResidueEnlargement C' (enlargeResidueField C' (coeffFieldAdjoin C'.κ T) R hR eps)) :
    IsFiniteResidueEnlargement C (enlargeResidueField C' (coeffFieldAdjoin C'.κ T) R hR eps) := by
  obtain ⟨κ₂, R₂, hR₂, eps₂, rfl, ⟨hκ₂, hfd₂⟩, hext₂⟩ := h1
  have hext₃ := eps_inclusion_of_isFiniteResidueEnlargement h2
  obtain ⟨h2', hfd⟩ := exists_finiteDimensional_coeffFieldAdjoin_of_le (F := C.κ) (κ := κ₂) hT hκ₂ hfd₂
  refine ⟨coeffFieldAdjoin κ₂ T, R, hR₂.trans hR, eps, rfl, ⟨h2', hfd⟩, fun z => ?_⟩
  have := hext₃ (Subalgebra.inclusion hR₂ z)
  exact this.trans (hext₂ z)

end Res

section Step

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

set_option maxHeartbeats 1000000 in

theorem exists_enlarge_isResidueOfEps (hac : IsAlgClosed E) (hacΩ : IsAlgClosed Ω) (hcΩ : CompleteSpace Ω) (C : RationalChart D)
    (hrat : C.IsOfRationalType) (β : unitBallResidueField Ω) (hβ : IsResidueAlgebraic C hrat.1 β) :
    ∃ (θ : E) (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω),
      (∀ t ∈ ({θ} : Finset E), IsIntegral C.κ t) ∧
      IsFiniteResidueEnlargement C (enlargeResidueField C (coeffFieldAdjoin C.κ {θ}) R₂ hR eps₂) ∧ (enlargeResidueField C (coeffFieldAdjoin C.κ {θ}) R₂ hR eps₂).IsOfRationalType ∧
      IsResidueOfEps (enlargeResidueField C (coeffFieldAdjoin C.κ {θ}) R₂ hR eps₂) β := by
  classical
  have hc := hrat.1
  have hk : ∀ c ∈ C.κ, c ∈ C.R := hc.isHenselizationAtOrigin.1
  haveI : CharZero C.κ := charZero_of_injective_algebraMap (algebraMap k C.κ).injective
  haveI := hacΩ
  haveI := hcΩ
  haveI hO : HenselianLocalRing (Algebra.normLeOneValuationSubring Ω) := Algebra.unitBallHenselianOfComplete Ω
  letI : Algebra C.κ (unitBallResidueField Ω) := (residueEval C hc).toAlgebra
  obtain ⟨Q, hQ0, hQβ⟩ := hβ
  have hβalg : IsAlgebraic C.κ β := ⟨Q, hQ0, by rw [aeval_def]; exact hQβ⟩
  have hβint : IsIntegral C.κ β := hβalg.isIntegral
  set p := minpoly C.κ β with hpdef
  have hpirr : Irreducible p := minpoly.irreducible hβint
  have hpm : p.Monic := minpoly.monic hβint
  have hsep : p.Separable := hpirr.separable
  have hdβ : aeval β (derivative p) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)

  have hdeg : (p.map (algebraMap C.κ E)).degree ≠ 0 := by
    rw [degree_map]; exact (minpoly.degree_pos hβint).ne'
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (p.map (algebraMap C.κ E)) hdeg
  have hθa : aeval θ p = 0 := by rw [IsRoot, eval_map] at hθ; rw [aeval_def]; exact hθ
  have hθint : IsIntegral C.κ θ := ⟨p, hpm, by rw [← aeval_def]; exact hθa⟩
  have hpθ : minpoly C.κ θ = p := (minpoly.eq_of_irreducible_of_monic hpirr hθa hpm).symm

  let e0O : C.κ →+* Algebra.normLeOneValuationSubring Ω := (epsToUnitBall C hc).comp (coeffFieldToSubringHom hk)
  have hphi : (residue (Algebra.normLeOneValuationSubring Ω)).comp e0O = algebraMap C.κ (unitBallResidueField Ω) := rfl
  let f := p.map e0O
  have hfm : f.Monic := hpm.map _
  obtain ⟨a0, ha0⟩ := residue_surjective β
  have hres : ∀ q : Polynomial C.κ, residue (Algebra.normLeOneValuationSubring Ω) ((q.map e0O).eval a0) = aeval β q := by
    intro q
    rw [eval_map, hom_eval₂, hphi, ha0, aeval_def]
  have hf0 : f.eval a0 ∈ maximalIdeal (Algebra.normLeOneValuationSubring Ω) := by
    rw [← residue_eq_zero_iff, hres, minpoly.aeval]
  have hfd : IsUnit (f.derivative.eval a0) := by
    rw [derivative_map]
    by_contra hnu
    apply hdβ
    rw [← hres]
    exact (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hnu)
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian f hfm a0 hf0 hfd
  have hra : residue (Algebra.normLeOneValuationSubring Ω) a = β := by
    rw [← ha0, ← sub_eq_zero, ← _root_.map_sub, residue_eq_zero_iff]; exact ha'

  let e0 : C.κ →+* Ω := (Algebra.normLeOneValuationSubring Ω).subtype.comp e0O
  letI : Algebra C.κ Ω := e0.toAlgebra
  have hroot : aeval (a : Ω) (minpoly C.κ θ) = 0 := by
    rw [hpθ, aeval_def]
    show eval₂ ((Algebra.normLeOneValuationSubring Ω).subtype.comp e0O) ((Algebra.normLeOneValuationSubring Ω).subtype a) p = 0
    rw [← hom_eval₂, ← eval_map]
    have : f.eval a = 0 := ha
    show ((f.eval a : Algebra.normLeOneValuationSubring Ω) : Ω) = 0
    rw [this]; rfl
  obtain ⟨τ0, hτ0⟩ := exists_algHom_adjoin_simple θ hθint (a : Ω) hroot
  have hset : IntermediateField.adjoin C.κ ((({θ} : Finset E)) : Set E) = IntermediateField.adjoin C.κ {θ} := by
    rw [Finset.coe_singleton]
  let τ : IntermediateField.adjoin C.κ ((({θ} : Finset E)) : Set E) →+* Ω :=
    τ0.toRingHom.comp (IntermediateField.equivOfEq hset).toAlgHom.toRingHom
  have hτ : ∀ c : C.κ, τ (algebraMap C.κ _ c) = C.toAmbient ⟨c, hrat.1.isHenselizationAtOrigin.1 c c.2⟩ := by
    intro c
    show τ0 ((IntermediateField.equivOfEq hset) (algebraMap C.κ _ c)) = _
    rw [AlgEquiv.commutes, AlgHom.commutes]
    rfl
  have hT : ∀ t ∈ ({θ} : Finset E), IsIntegral C.κ t := by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht; exact hθint
  obtain ⟨R₂, hR, eps₂, hE, hrat₂, hval⟩ := exists_enlarge_prescribed_eval hac hacΩ hcΩ C hrat {θ} hT τ hτ
  refine ⟨θ, R₂, hR, eps₂, hT, hE, hrat₂, ?_⟩
  have hθκ : θ ∈ coeffFieldAdjoin C.κ ({θ} : Finset E) := mem_coeffFieldAdjoin_of_mem (Finset.mem_singleton_self θ)
  have hθR : θ ∈ R₂ := hrat₂.1.isHenselizationAtOrigin.1 θ hθκ
  refine ⟨θ, hθκ, hθR, a, ?_, hra⟩
  show (a : Ω) = eps₂ ⟨θ, hθR⟩
  rw [hval θ ((IntermediateField.mem_restrictScalars k).1 hθκ) hθR]
  show (a : Ω) = τ0 ((IntermediateField.equivOfEq hset) ⟨θ, _⟩)
  have e : (IntermediateField.equivOfEq hset) ⟨θ, (IntermediateField.mem_restrictScalars k).1 hθκ⟩ =
      IntermediateField.AdjoinSimple.gen C.κ θ := Subtype.ext rfl
  rw [e, hτ0]

theorem exists_enlarge_isResidueOfEps_finset (hac : IsAlgClosed E) (hacΩ : IsAlgClosed Ω) (hcΩ : CompleteSpace Ω) (C : RationalChart D)
    (hrat : C.IsOfRationalType) (S : Finset (unitBallResidueField Ω)) (hS : ∀ β ∈ S, IsResidueAlgebraic C hrat.1 β) :
    ∃ C₂ : RationalChart D, IsFiniteResidueEnlargement C C₂ ∧ C₂.IsOfRationalType ∧ ∀ β ∈ S, IsResidueOfEps C₂ β := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨C, isFiniteResidueEnlargement_refl C, hrat, fun β hβ => absurd hβ (Finset.notMem_empty β)⟩
  | insert β S hβS ih =>
    obtain ⟨C₂, hE, hrat₂, hhit⟩ := ih (fun β' h => hS β' (Finset.mem_insert_of_mem h))
    have hβ₂ : IsResidueAlgebraic C₂ hrat₂.1 β := isResidueAlgebraic_of_isFiniteResidueEnlargement hE hrat.1 hrat₂.1 (hS β (Finset.mem_insert_self β S))
    obtain ⟨θ, R₃, hR, eps₃, hT, hE₃, hrat₃, hβ₃⟩ := exists_enlarge_isResidueOfEps hac hacΩ hcΩ C₂ hrat₂ β hβ₂
    refine ⟨_, isFiniteResidueEnlargement_trans_coeffFieldAdjoin hE {θ} hT R₃ hR eps₃ hE₃, hrat₃, fun β' hβ' => ?_⟩
    rcases Finset.mem_insert.1 hβ' with rfl | h
    · exact hβ₃
    · exact isResidueOfEps_of_isFiniteResidueEnlargement hE₃ (hhit β' h)

end Step

end Foliation.AllRanks.Local.Slicing
