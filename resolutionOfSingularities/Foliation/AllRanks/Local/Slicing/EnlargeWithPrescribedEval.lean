import Foliation.AllRanks.Local.Slicing.EnlargeCoefficientFieldCore

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.LocalToGlobal Slicing Curves.Local.Derivations

section Kap

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {κ : IntermediateField k E} {T : Finset E}
variable (hT : ∀ t ∈ T, IsIntegral κ t)
include hT

theorem finiteDimensional_adjoin_integral_finset : FiniteDimensional κ (IntermediateField.adjoin κ (T : Set E)) :=
  IntermediateField.finiteDimensional_adjoin fun _ ht => hT _ ht

theorem finiteDimensional_coeffFieldAdjoin_extendScalars :
    FiniteDimensional κ (IntermediateField.extendScalars (le_coeffFieldAdjoin (κ := κ) (T := T))) :=
  extendScalars_coeffFieldAdjoin (κ := κ) (T := T) ▸ finiteDimensional_adjoin_integral_finset hT

theorem isIntegral_of_mem_coeffFieldAdjoin' {c : E} (hc : c ∈ coeffFieldAdjoin κ T) : IsIntegral κ c := by
  haveI := finiteDimensional_adjoin_integral_finset hT
  have := IsIntegral.of_finite κ
    (⟨c, (IntermediateField.mem_restrictScalars k).1 hc⟩ : IntermediateField.adjoin κ (T : Set E))
  exact this.map (IsScalarTower.toAlgHom κ (IntermediateField.adjoin κ (T : Set E)) E)

theorem algebraicIndependent_coeffFieldAdjoin' {W : Type} {x : W → E} (hx : AlgebraicIndependent κ x) :
    AlgebraicIndependent (coeffFieldAdjoin κ T) x := by
  haveI := finiteDimensional_adjoin_integral_finset hT
  haveI : Algebra.IsAlgebraic κ (IntermediateField.adjoin κ (T : Set E)) := Algebra.IsAlgebraic.of_finite _ _
  exact hx.extendScalars (IntermediateField.adjoin κ (T : Set E))

theorem valuation_eq_one_of_mem_coeffFieldAdjoin' (V : ValuationSubring E) (hκV : ∀ c ∈ κ, c ∈ V) :
    ∀ c ∈ coeffFieldAdjoin κ T, c ≠ 0 → V.valuation c = 1 := by
  intro c hc hc0
  have h1 := mem_valuationSubring_of_isIntegral V hκV (isIntegral_of_mem_coeffFieldAdjoin' hT hc)
  have hc' : c⁻¹ ∈ coeffFieldAdjoin κ T := (coeffFieldAdjoin κ T).inv_mem hc
  have h2 := mem_valuationSubring_of_isIntegral V hκV (isIntegral_of_mem_coeffFieldAdjoin' hT hc')
  refine Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((V.valuation_le_one_iff _).2 h1) ((V.valuation_le_one_iff _).2 h2) ?_
  rw [← map_mul, mul_inv_cancel₀ hc0, map_one]

theorem exists_finiteDimensional_coeffFieldAdjoin_of_le {F : IntermediateField k E} (h1 : F ≤ κ)
    (hF : FiniteDimensional F (IntermediateField.extendScalars h1)) :
    ∃ h2 : F ≤ coeffFieldAdjoin κ T, FiniteDimensional F (IntermediateField.extendScalars h2) := by
  have h2 : F ≤ coeffFieldAdjoin κ T := h1.trans le_coeffFieldAdjoin
  refine ⟨h2, ?_⟩
  let A := IntermediateField.extendScalars h1
  let G := IntermediateField.adjoin F (T : Set E)
  haveI := hF
  haveI : Algebra.IsIntegral F A := Algebra.IsIntegral.of_finite F A
  have hG : FiniteDimensional F G := by
    refine IntermediateField.finiteDimensional_adjoin fun t ht => ?_
    have htκ := hT t ht
    have htA : IsIntegral A t := by
      obtain ⟨p, hpm, hp⟩ := htκ
      let i : κ →+* A :=
        { toFun := fun c => ⟨c, (IntermediateField.mem_extendScalars _).2 c.2⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      refine ⟨p.map i, hpm.map i, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp
    exact isIntegral_trans t htA
  haveI := hG
  have hA : A ≤ A ⊔ G := le_sup_left
  have hGs : G ≤ A ⊔ G := le_sup_right
  have heq : IntermediateField.extendScalars h2 = A ⊔ G := by
    apply le_antisymm
    · intro x hx
      have hκM : κ ≤ (A ⊔ G).restrictScalars k := fun c hc =>
        (IntermediateField.mem_restrictScalars k).2 (hA ((IntermediateField.mem_extendScalars _).2 hc))
      have hL : IntermediateField.adjoin κ (T : Set E) ≤ IntermediateField.extendScalars hκM := by
        rw [IntermediateField.adjoin_le_iff]
        intro t ht
        exact (IntermediateField.mem_extendScalars _).2 ((IntermediateField.mem_restrictScalars k).2
          (hGs (IntermediateField.subset_adjoin F (T : Set E) ht)))
      have hx1 : x ∈ IntermediateField.adjoin κ (T : Set E) :=
        (IntermediateField.mem_restrictScalars k).1 ((IntermediateField.mem_extendScalars _).1 hx)
      exact (IntermediateField.mem_restrictScalars k).1 ((IntermediateField.mem_extendScalars _).1 (hL hx1))
    · refine sup_le (fun c hc => ?_) ?_
      · exact (IntermediateField.mem_extendScalars _).2 (le_coeffFieldAdjoin ((IntermediateField.mem_extendScalars _).1 hc))
      · rw [IntermediateField.adjoin_le_iff]
        intro t ht
        exact (IntermediateField.mem_extendScalars _).2 (mem_coeffFieldAdjoin_of_mem ht)
  rw [heq]
  infer_instance

end Kap

section Core

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

set_option maxHeartbeats 1000000 in

theorem exists_enlarge_prescribed_eval (hac : IsAlgClosed E) (hacΩ : IsAlgClosed Ω) (hcΩ : CompleteSpace Ω) (C : RationalChart D)
    (hrat : C.IsOfRationalType) (T : Finset E) (hT : ∀ t ∈ T, IsIntegral C.κ t)
    (τ : IntermediateField.adjoin C.κ (T : Set E) →+* Ω)
    (hτ : ∀ c : C.κ, τ (algebraMap C.κ _ c) = C.toAmbient ⟨c, hrat.1.isHenselizationAtOrigin.1 c c.2⟩) :
    ∃ (R₂ : Subalgebra k E) (hR : C.R ≤ R₂) (eps₂ : R₂ →ₐ[k] Ω),
      IsFiniteResidueEnlargement C (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂) ∧ (enlargeResidueField C (coeffFieldAdjoin C.κ T) R₂ hR eps₂).IsOfRationalType ∧
      ∀ (c : E) (hc : c ∈ IntermediateField.adjoin C.κ (T : Set E)) (h : c ∈ R₂), eps₂ ⟨c, h⟩ = τ ⟨c, hc⟩ := by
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
  have hind : AlgebraicIndependent (coeffFieldAdjoin C.κ T) x := algebraicIndependent_coeffFieldAdjoin' hT hind0
  have hK1 := valuation_eq_one_of_mem_coeffFieldAdjoin' hT V (fun c hc => hRV c (hk c hc))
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
  let L := IntermediateField.adjoin C.κ (T : Set E)
  haveI : FiniteDimensional C.κ L := finiteDimensional_adjoin_integral_finset hT
  have he0 : ∀ c : C.κ, ‖e0 c‖ ≤ 1 := fun c => hc.norm_toAmbient_le_one _
  have hτe : τ.comp (algebraMap C.κ L) = e0 := RingHom.ext fun c => hτ c
  have hτ1 : ∀ c : L, ‖τ c‖ ≤ 1 := by
    intro c
    have hci : IsIntegral C.κ c := IsIntegral.of_finite C.κ c
    have hroot : ((minpoly C.κ c).map e0).eval (τ c) = 0 := by
      rw [Polynomial.eval_map, ← hτe, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have := Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem (Algebra.normLeOneValuationSubring Ω) ((minpoly C.κ c).map e0) ((minpoly.monic hci).map _)
      (fun i => by
        rw [Polynomial.coeff_map, Algebra.mem_normLeOneValuationSubring_iff]
        exact he0 _)
      hroot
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
        rw [e2, hτ]
        exact C.toAmbient.commutes c }
  have hτval : ∀ (c : E) (hc : c ∈ L) (h : c ∈ R₂), eps₂ ⟨c, h⟩ = τ ⟨c, hc⟩ := by
    intro c hcL h
    have h2 := hψ.1 (⟨c, (IntermediateField.mem_restrictScalars k).2 hcL⟩ : coeffFieldAdjoin C.κ T) h
    show ((ψ ⟨c, h⟩ : Algebra.normLeOneValuationSubring Ω) : Ω) = τ ⟨c, hcL⟩
    rw [h2]
    rfl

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
        rw [e2, hτ]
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
  refine ⟨R₂, hR, eps₂, ⟨coeffFieldAdjoin C.κ T, R₂, hR, eps₂, rfl, ⟨le_coeffFieldAdjoin, finiteDimensional_coeffFieldAdjoin_extendScalars hT⟩, hext⟩, ?_, hτval⟩
  exact isOfRationalType_enlarge hext ⟨hc, hA, hB, hQ, hS4⟩ le_coeffFieldAdjoin (exists_finiteDimensional_coeffFieldAdjoin_of_le hT h1 hF1) hensC hint hloc

end Core

end Foliation.AllRanks.Local.Slicing
