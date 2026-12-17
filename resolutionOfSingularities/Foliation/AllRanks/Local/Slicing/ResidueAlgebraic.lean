import Foliation.AllRanks.Local.Slicing.ResidueOfUnitsAlgebraic

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Polynomial Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
  {D : UniformizationData k Ω E} {C : RationalChart D}

theorem eps_vars_mem_relAlgClosure (h : IsRationalChartData C) (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) : C.toAmbient (C.vars v) ∈ relAlgClosure D.residueField := by
  rcases v with i | i | p
  · have := epsExtended_xp_mem_relAlgClosure h i; rwa [epsExtended_of_mem C (C.monomialParam i).2] at this
  · have := epsExtended_sg_mem_relAlgClosure h i; rwa [epsExtended_of_mem C (C.boundaryParam i).2] at this
  · have := epsExtended_u_mem_relAlgClosure h p; rwa [epsExtended_of_mem C (C.u p).2] at this

theorem eps_mem_relAlgClosure (h : IsRationalChartData C) [IsAlgClosed Ω] [CompleteSpace Ω] (z : C.R) : C.toAmbient z ∈ relAlgClosure D.residueField := by
  obtain ⟨hκR, hHL, hy, -, hUP⟩ := h.isRational.1.isHenselizationAtOrigin
  haveI : HenselianLocalRing C.R := hHL
  haveI hRL : IsLocalRing C.R := hHL.toIsLocalRing
  have hsmall : ∀ v, ‖C.toAmbient (C.vars v)‖ < 1 := fun v =>
    (h.isRational.1.not_isUnit_iff_norm_toAmbient_lt_one _).mp fun hu => (mem_maximalIdeal _).mp (hy v) hu
  haveI : IsAlgClosed (relAlgClosure D.residueField) := isAlgClosed_relAlgClosure D.residueField
  set Ka := relAlgClosure D.residueField
  let B := Algebra.normLeOneValuationSubring Ka
  haveI hB : HenselianLocalRing B := Algebra.valuationRingHenselianOfAlgClosed Ka B
  let B' := Algebra.normLeOneValuationSubring Ω
  haveI hB' : HenselianLocalRing B' := Algebra.unitBallHenselianOfComplete Ω
  have hint := h.isRational.1.norm_toAmbient_le_one

  let toB : ∀ x : Ω, x ∈ Ka → ‖x‖ ≤ 1 → B := fun x hx hn => ⟨⟨x, hx⟩, (Algebra.mem_normLeOneValuationSubring_iff _).2 hn⟩
  let toB' : ∀ x : Ω, ‖x‖ ≤ 1 → B' := fun x hn => ⟨x, (Algebra.mem_normLeOneValuationSubring_iff _).2 hn⟩
  have hκK : ∀ c : C.κ, C.toAmbient ⟨c, hκR c c.2⟩ ∈ Ka := fun c => by
    have := epsExtended_mem_relAlgClosure_of_mem_kappa h c.2; rwa [epsExtended_of_mem C (hκR c c.2)] at this
  let φκ : C.κ →+* B :=
    { toFun := fun c => toB (C.toAmbient ⟨c, hκR c c.2⟩) (hκK c) (hint _)
      map_one' := Subtype.ext (Subtype.ext (by show C.toAmbient ⟨(1 : E), _⟩ = 1; exact _root_.map_one C.toAmbient))
      map_mul' := fun c d => Subtype.ext (Subtype.ext (by
        show C.toAmbient ⟨(c : E) * d, _⟩ = C.toAmbient ⟨c, _⟩ * C.toAmbient ⟨d, _⟩; rw [← _root_.map_mul]; rfl))
      map_zero' := Subtype.ext (Subtype.ext (by show C.toAmbient ⟨(0 : E), _⟩ = 0; exact _root_.map_zero C.toAmbient))
      map_add' := fun c d => Subtype.ext (Subtype.ext (by
        show C.toAmbient ⟨(c : E) + d, _⟩ = C.toAmbient ⟨c, _⟩ + C.toAmbient ⟨d, _⟩; rw [← _root_.map_add]; rfl)) }
  let φκ' : C.κ →+* B' :=
    { toFun := fun c => toB' (C.toAmbient ⟨c, hκR c c.2⟩) (hint _)
      map_one' := Subtype.ext (by show C.toAmbient ⟨(1 : E), _⟩ = 1; exact _root_.map_one C.toAmbient)
      map_mul' := fun c d => Subtype.ext (by
        show C.toAmbient ⟨(c : E) * d, _⟩ = C.toAmbient ⟨c, _⟩ * C.toAmbient ⟨d, _⟩; rw [← _root_.map_mul]; rfl)
      map_zero' := Subtype.ext (by show C.toAmbient ⟨(0 : E), _⟩ = 0; exact _root_.map_zero C.toAmbient)
      map_add' := fun c d => Subtype.ext (by
        show C.toAmbient ⟨(c : E) + d, _⟩ = C.toAmbient ⟨c, _⟩ + C.toAmbient ⟨d, _⟩; rw [← _root_.map_add]; rfl) }
  letI : Algebra C.κ B := φκ.toAlgebra
  letI : Algebra C.κ B' := φκ'.toAlgebra
  let b : _ → B := fun v => toB (C.toAmbient (C.vars v)) (eps_vars_mem_relAlgClosure h v) (hint _)
  let b' : _ → B' := fun v => toB' (C.toAmbient (C.vars v)) (hint _)
  have hb : ∀ v, b v ∈ maximalIdeal B := fun v => (Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff _).2 (hsmall v)
  have hb' : ∀ v, b' v ∈ maximalIdeal B' := fun v => (Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff _).2 (hsmall v)
  obtain ⟨ψ, ⟨hψκ, hψv⟩, -⟩ := hUP B b hb
  obtain ⟨ψ', -, huniq⟩ := hUP B' b' hb'

  let incl : B →+* B' :=
    { toFun := fun x => toB' ((x : Ka) : Ω) ((Algebra.mem_normLeOneValuationSubring_iff _).1 x.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ1 : C.R →+* B' :=
    { toFun := fun z => toB' (C.toAmbient z) (hint z)
      map_one' := Subtype.ext (_root_.map_one C.toAmbient)
      map_mul' := fun z w => Subtype.ext (_root_.map_mul C.toAmbient z w)
      map_zero' := Subtype.ext (_root_.map_zero C.toAmbient)
      map_add' := fun z w => Subtype.ext (_root_.map_add C.toAmbient z w) }
  have h1 := huniq φ1 ⟨fun c hc => Subtype.ext rfl, fun v => Subtype.ext rfl⟩
  have h2 := huniq (incl.comp ψ) ⟨fun c hc => by
      show incl (ψ ⟨c, hc⟩) = _
      rw [hψκ c hc]; exact Subtype.ext rfl,
    fun v => by show incl (ψ _) = _; rw [hψv v]; exact Subtype.ext rfl⟩
  have e : φ1 z = incl (ψ z) := by rw [h1, ← h2]; rfl
  have e2 : C.toAmbient z = ((ψ z : Ka) : Ω) := congrArg Subtype.val e
  rw [e2]; exact (ψ z : Ka).2

end Foliation.AllRanks.Local.Slicing
