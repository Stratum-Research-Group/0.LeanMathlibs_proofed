import Foliation.AllRanks.Local.Slicing.EnlargedCoefficientField

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Curves.Local.Derivations

section Core

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem exists_enlarge_coeffFieldAdjoin (hac : IsAlgClosed E) (hacΩ : IsAlgClosed Ω) (hcΩ : CompleteSpace Ω) (C : RationalChart D)
    (hrat : C.IsOfRationalType) (T : Finset E) (hT : ∀ t ∈ T, ∃ N : ℕ, 0 < N ∧ t ^ N ∈ C.κ) :
    ∃ (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω),
      IsFiniteResidueEnlargement C (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂) ∧ (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂).IsOfRationalType := by
  obtain ⟨hc, hA, hB, hQ, hS4⟩ := hrat
  have hens := hc.isHenselizationAtOrigin
  haveI hRl : IsLocalRing C.R := isLocalRing_of_isHenselizationAtOrigin hens
  obtain ⟨V, hRV, hRdom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating C.R
  have hk : ∀ c ∈ C.κ, c ∈ C.R := hens.1
  have hymax : ∀ v, C.vars v ∈ maximalIdeal C.R := by
    obtain ⟨_, _, h, _, _⟩ := hc.isHenselizationAtOrigin
    exact h
  let x : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → E := fun v => ((C.vars v : C.R) : E)
  have hind0 : AlgebraicIndependent C.κ x := algebraicIndependent_vars_of_isHenselizationAtOrigin hens
  have hind : AlgebraicIndependent (coeffFieldAdjoin C.κ T) x := algebraicIndependent_coeffFieldAdjoin hT hind0
  have hK1 := valuation_eq_one_of_mem_coeffFieldAdjoin V hT (fun c hc => hRV c (hk c hc))
  have hx : ∀ v, V.valuation (x v) < 1 := fun v => valuation_lt_one_of_mem_maximalIdeal V hRV hRdom (hymax v)
  let R₂ := hensLocalPolyAtOrigin V hac htriv hK1 hx hind
  let y₂ := hensLocalPolyAtOriginVar (V := V) (hac := hac) (htriv := htriv) (hK1 := hK1) (hx := hx) (hind := hind)
  have hens₂ : IsHenselizationAtOrigin (coeffFieldAdjoin C.κ T) R₂ y₂ := isHenselizationAtOrigin_hensLocalPolyAtOrigin
  have hR : C.R ≤ R₂ := le_henselianSubring_of_isHenselizationAtOrigin hens V hac hRV hx R₂ (fun c hc => mem_hensLocalPolyAtOrigin_of_mem_coeffField (le_coeffFieldAdjoin hc)) hensLocalPolyAtOrigin_le_valuationSubring y₂
    (fun v => rfl) (fun v => (mem_maximalIdeal_hensLocalPolyAtOrigin_iff _).2 (hx v))

  haveI := hacΩ
  haveI := hcΩ
  haveI hO : HenselianLocalRing (Algebra.normLeOneValuationSubring Ω) := Algebra.unitBallHenselianOfComplete Ω
  let e0 : C.κ →+* Ω := C.toAmbient.toRingHom.comp (coeffFieldToSubringHom hk)
  letI : Algebra C.κ Ω := e0.toAlgebra
  let L := IntermediateField.adjoin C.κ (T : Set E)
  haveI : FiniteDimensional C.κ L := finiteDimensional_adjoin_adjoinedSet hT
  haveI : Algebra.IsAlgebraic C.κ L := Algebra.IsAlgebraic.of_finite _ _
  haveI : FaithfulSMul C.κ L := (faithfulSMul_iff_algebraMap_injective C.κ L).2 (algebraMap C.κ L).injective
  haveI : FaithfulSMul C.κ Ω := (faithfulSMul_iff_algebraMap_injective C.κ Ω).2 (algebraMap C.κ Ω).injective
  haveI : Module.IsTorsionFree C.κ L := FaithfulSMul.to_isTorsionFree C.κ L
  haveI : Module.IsTorsionFree C.κ Ω := FaithfulSMul.to_isTorsionFree C.κ Ω
  let τ : L →ₐ[C.κ] Ω := IsAlgClosed.lift
  have he0 : ∀ c : C.κ, ‖e0 c‖ ≤ 1 := fun c => hc.norm_toAmbient_le_one _
  have hτ1 : ∀ c : L, ‖τ c‖ ≤ 1 := by
    intro c
    have hci : IsIntegral C.κ c := IsIntegral.of_finite C.κ c
    have hroot : Polynomial.aeval (τ c) (minpoly C.κ c) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have := Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem (Algebra.normLeOneValuationSubring Ω) ((minpoly C.κ c).map (algebraMap C.κ Ω)) ((minpoly.monic hci).map _)
      (fun i => by
        rw [Polynomial.coeff_map, Algebra.mem_normLeOneValuationSubring_iff]
        exact he0 _)
      (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact hroot)
    exact (Algebra.mem_normLeOneValuationSubring_iff _).1 this
  let τO : coeffFieldAdjoin C.κ T →+* Algebra.normLeOneValuationSubring Ω :=
    { toFun := fun c => ⟨τ ⟨c.1, c.2⟩, (Algebra.mem_normLeOneValuationSubring_iff _).2 (hτ1 _)⟩
      map_one' := Subtype.ext (by
        show τ ⟨(1 : E), _⟩ = 1
        exact (congrArg τ (Subtype.ext rfl : (⟨(1 : E), _⟩ : L) = 1)).trans (map_one τ))
      map_mul' := fun a b => Subtype.ext (by
        show τ ⟨a.1 * b.1, _⟩ = τ ⟨a.1, a.2⟩ * τ ⟨b.1, b.2⟩
        rw [← map_mul]; rfl)
      map_zero' := Subtype.ext (by
        show τ ⟨(0 : E), _⟩ = 0
        exact (congrArg τ (Subtype.ext rfl : (⟨(0 : E), _⟩ : L) = 0)).trans (map_zero τ))
      map_add' := fun a b => Subtype.ext (by
        show τ ⟨a.1 + b.1, _⟩ = τ ⟨a.1, a.2⟩ + τ ⟨b.1, b.2⟩
        rw [← map_add]; rfl) }
  letI : Algebra (coeffFieldAdjoin C.κ T) (Algebra.normLeOneValuationSubring Ω) := τO.toAlgebra
  have hvnu : ∀ v, ¬ IsUnit (C.vars v) := fun v => (mem_maximalIdeal _).1 (hymax v)
  let b : (Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) → Algebra.normLeOneValuationSubring Ω :=
    fun v => ⟨C.toAmbient (C.vars v), (Algebra.mem_normLeOneValuationSubring_iff _).2 (hc.norm_toAmbient_le_one _)⟩
  have hb : ∀ v, b v ∈ maximalIdeal (Algebra.normLeOneValuationSubring Ω) := fun v =>
    (Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff _).2 ((hc.not_isUnit_iff_norm_toAmbient_lt_one _).1 (hvnu v))
  obtain ⟨hk₂, hHL₂, hy₂, hspan₂, hUP₂⟩ := hens₂
  obtain ⟨ψ, hψ, -⟩ := hUP₂ (Algebra.normLeOneValuationSubring Ω) b hb
  let eps₂ : R₂ →ₐ[k] Ω :=
    { toRingHom := (Algebra.normLeOneValuationSubring Ω).subtype.comp ψ
      commutes' := fun c => by
        have hc2 : algebraMap k E c ∈ C.κ := C.κ.algebraMap_mem c
        have h2 := hψ.1 (⟨algebraMap k E c, le_coeffFieldAdjoin hc2⟩ : coeffFieldAdjoin C.κ T) (Subalgebra.algebraMap_mem R₂ c)
        have e1 : (algebraMap k R₂ c) = ⟨algebraMap k E c, Subalgebra.algebraMap_mem R₂ c⟩ := rfl
        show ((ψ (algebraMap k R₂ c) : Algebra.normLeOneValuationSubring Ω) : Ω) = algebraMap k Ω c
        rw [e1, h2]
        show τ ⟨algebraMap k E c, _⟩ = algebraMap k Ω c
        have e2 : (⟨algebraMap k E c, (le_coeffFieldAdjoin hc2 : _)⟩ : L) = algebraMap C.κ L ⟨algebraMap k E c, hc2⟩ :=
          Subtype.ext rfl
        rw [e2, AlgHom.commutes]
        show C.toAmbient (coeffFieldToSubringHom hk ⟨algebraMap k E c, hc2⟩) = algebraMap k Ω c
        rw [← C.toAmbient.commutes c]
        rfl }

  have hext : ∀ z : C.R, eps₂ (Subalgebra.inclusion hR z) = C.toAmbient z := by
    let eO : C.κ →+* Algebra.normLeOneValuationSubring Ω :=
      { toFun := fun c => ⟨e0 c, (Algebra.mem_normLeOneValuationSubring_iff _).2 (he0 c)⟩
        map_one' := Subtype.ext (map_one e0)
        map_mul' := fun a b => Subtype.ext (map_mul e0 a b)
        map_zero' := Subtype.ext (map_zero e0)
        map_add' := fun a b => Subtype.ext (map_add e0 a b) }
    letI : Algebra C.κ (Algebra.normLeOneValuationSubring Ω) := eO.toAlgebra
    obtain ⟨-, -, -, -, hUP⟩ := hc.isHenselizationAtOrigin
    obtain ⟨ψ0, -, hu0⟩ := hUP (Algebra.normLeOneValuationSubring Ω) b hb
    let epsO : C.R →+* Algebra.normLeOneValuationSubring Ω :=
      { toFun := fun z => ⟨C.toAmbient z, (Algebra.mem_normLeOneValuationSubring_iff _).2 (hc.norm_toAmbient_le_one _)⟩
        map_one' := Subtype.ext (map_one C.toAmbient)
        map_mul' := fun a b => Subtype.ext (map_mul C.toAmbient a b)
        map_zero' := Subtype.ext (map_zero C.toAmbient)
        map_add' := fun a b => Subtype.ext (map_add C.toAmbient a b) }
    have h1 : ψ.comp (Subalgebra.inclusion hR).toRingHom = ψ0 := by
      refine hu0 _ ⟨fun c h => ?_, fun v => ?_⟩
      · have h2 := hψ.1 (⟨c, le_coeffFieldAdjoin c.2⟩ : coeffFieldAdjoin C.κ T) (hR h)
        show ψ ⟨(c : E), hR h⟩ = _
        rw [h2]
        apply Subtype.ext
        show τ ⟨(c : E), _⟩ = e0 c
        have e2 : (⟨(c : E), (le_coeffFieldAdjoin c.2 : _)⟩ : L) = algebraMap C.κ L c := Subtype.ext rfl
        rw [e2, AlgHom.commutes]
        rfl
      · exact hψ.2 v
    have h2 : epsO = ψ0 := hu0 _ ⟨fun c h => Subtype.ext rfl, fun v => rfl⟩
    intro z
    have := congrArg (fun f : C.R →+* Algebra.normLeOneValuationSubring Ω => ((f z : Algebra.normLeOneValuationSubring Ω) : Ω)) (h1.trans h2.symm)
    exact this
  have hint : ∀ z, ‖eps₂ z‖ ≤ 1 := fun z => (Algebra.mem_normLeOneValuationSubring_iff _).1 (ψ z).2
  have hloc : ∀ z, ¬ IsUnit z ↔ ‖eps₂ z‖ < 1 := by
    intro z
    constructor
    · intro hz
      have hzm : z ∈ maximalIdeal R₂ := (mem_maximalIdeal _).2 hz
      rw [← hspan₂] at hzm
      have h1 := Ideal.mem_map_of_mem ψ hzm
      rw [Ideal.map_span] at h1
      have h2 : ψ z ∈ maximalIdeal (Algebra.normLeOneValuationSubring Ω) := by
        refine (Ideal.span_le.2 ?_) h1
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        rw [hψ.2 v]
        exact hb v
      exact (Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff _).1 h2
    · intro h hu
      have := (Algebra.isUnit_normLeOneValuationSubring_iff _).1 (hu.map ψ)
      exact absurd this (ne_of_lt h)
  have hvars : (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂).vars = y₂ := by
    funext v
    apply Subtype.ext
    exact vars_enlarge C (coeffFieldAdjoin C.κ T) R₂ hR eps₂ v
  have hensC : IsHenselizationAtOrigin (coeffFieldAdjoin C.κ T) R₂ (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂).vars := by
    rw [hvars]; exact ⟨hk₂, hHL₂, hy₂, hspan₂, hUP₂⟩
  obtain ⟨h1, hF1⟩ := hc.κ_fin
  refine ⟨R₂, hR, eps₂, ⟨coeffFieldAdjoin C.κ T, R₂, hR, eps₂, rfl, ⟨le_coeffFieldAdjoin, finiteDimensional_extendScalars_coeffFieldAdjoin hT⟩, hext⟩, ?_⟩
  exact isOfRationalType_enlarge hext ⟨hc, hA, hB, hQ, hS4⟩ le_coeffFieldAdjoin (finiteDimensional_base_coeffFieldAdjoin hT h1 hF1) hensC hint hloc

end Core

end Foliation.AllRanks.Local.Slicing
