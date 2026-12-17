import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.MonoidFace
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts AddMonoidAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c d m : ℕ}

abbrev MonomialIndex (r c d : ℕ) := (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)

def maximalIdeal (vk : Valuation k NNReal) : Ideal vk.integer where
  carrier := {x | vk (x : k) < 1}
  add_mem' := fun ha hb => lt_of_le_of_lt (vk.map_add _ _) (max_lt ha hb)
  zero_mem' := by show vk ((0 : vk.integer) : k) < 1; simp
  smul_mem' := fun c x hx => by
    show vk ((c : k) * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hx

instance instIsMaximalMaximalIdeal : (maximalIdeal vk).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have : vk ((1 : vk.integer) : k) < 1 := h
    simp at this
  · have h1 : vk (x : k) = 1 := le_antisymm x.2 (not_lt.1 hx)
    have hi : vk (x : k)⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
    have hx0 : (x : k) ≠ 0 := (Valuation.ne_zero_iff vk).1 (by rw [h1]; exact one_ne_zero)
    have : (1 : vk.integer) = (⟨(x : k)⁻¹, hi⟩ : vk.integer) * x := Subtype.ext (by
      show (1 : k) = (x : k)⁻¹ * x
      rw [inv_mul_cancel₀ hx0])
    rw [this]; exact J.mul_mem_left _ hxJ

abbrev ResidueField (vk : Valuation k NNReal) := vk.integer ⧸ maximalIdeal vk
instance instFieldResidueField : Field (ResidueField vk) := Ideal.Quotient.field _

section
variable (c d) (t : Fin m → Fin r → kˣ)
abbrev integralMonomialAlgebra := PolytopeSubalgebraNormality.polytopeSubalgebra (vk := vk) c d t

def monomialIdealOutsideFace (F : Set (k × (Fin r → ℤ))) : Ideal (integralMonomialAlgebra (vk := vk) c d t) :=
  Ideal.span {x | ∃ q ∈ polytopeMonoid vk t, q.1 ≠ 0 ∧ q ∉ F ∧ (x : AddMonoidAlgebra k (MonomialIndex r c d)) = single (⟨q.2, trivial⟩, 0) q.1}
end

variable {t : Fin m → Fin r → kˣ} {s₀ : Fin m} {F : Set (k × (Fin r → ℤ))}

def integralSingle (t : Fin m → Fin r → kˣ) (p : MonomialIndex r c d) (b : k) (hb : (b, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid vk t) : integralMonomialAlgebra (vk := vk) c d t :=
  ⟨single p b, PolytopeSubalgebraNormality.single_mem_polytopeSubalgebra t p b hb⟩

theorem coe_algebraMap_eq_single_zero (a : vk.integer) :
    ((algebraMap vk.integer (integralMonomialAlgebra (vk := vk) c d t) a : integralMonomialAlgebra (vk := vk) c d t) : AddMonoidAlgebra k (MonomialIndex r c d)) = single 0 (a : k) := rfl

theorem coeff_mem_polytopeMonoid (x : integralMonomialAlgebra (vk := vk) c d t) (p : MonomialIndex r c d) : ((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid vk t :=
  PolytopeSubalgebraNormality.coeff_mem_polytopeMonoid_of_mem_polytopeSubalgebra t x x.2 p

def idealOfSupportOutsideFace (c d : ℕ) (h : IsVerticalFace vk t s₀ F) : Ideal (integralMonomialAlgebra (vk := vk) c d t) where
  carrier := {x | ∀ p : MonomialIndex r c d, (p.1 : Fin r → ℤ) ∈ faceExponents h → valuationAt vk (t s₀) ((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p, (p.1 : Fin r → ℤ)) < 1}
  zero_mem' := by
    intro p _
    show vk ((0 : k) * _) < 1
    simp
  add_mem' := by
    intro x y hx hy p hp
    show vk (((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p + (y : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p) * _) < 1
    rw [add_mul]
    exact lt_of_le_of_lt (vk.map_add _ _) (max_lt (hx p hp) (hy p hp))
  smul_mem' := by
    classical
    intro z x hx p hp
    show vk (((z : AddMonoidAlgebra k (MonomialIndex r c d)) * (x : AddMonoidAlgebra k (MonomialIndex r c d))).coeff p * _) < 1
    rw [coeff_mul, Finsupp.sum, Finset.sum_mul]
    refine Valuation.map_sum_lt vk one_ne_zero fun p1 _ => ?_
    rw [Finsupp.sum, Finset.sum_mul]
    refine Valuation.map_sum_lt vk one_ne_zero fun p2 _ => ?_
    split_ifs with he
    · subst he
      have h1 := valuationAt_mul (vk := vk) (t s₀) ((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p2, (p2.1 : Fin r → ℤ))
        ((z : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p1, (p1.1 : Fin r → ℤ))
      have h2 : vk ((z : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p1 * (x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p2 *
          (unitMonomial (t s₀) (((p1 + p2).1 : (⊤ : AddSubmonoid (Fin r → ℤ))) : Fin r → ℤ) : k)) =
          valuationAt vk (t s₀) ((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p2 * (z : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p1,
            (p2.1 : Fin r → ℤ) + (p1.1 : Fin r → ℤ)) := by
        show _ = vk _
        rw [mul_comm ((z : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p1), add_comm (p2.1 : Fin r → ℤ)]; rfl
      rw [h2]
      have hz := coeff_mem_polytopeMonoid z p1 s₀
      have hxq := coeff_mem_polytopeMonoid x p2 s₀
      by_contra hlt
      have h3 : valuationAt vk (t s₀) ((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p2 * (z : AddMonoidAlgebra k (MonomialIndex r c d)).coeff p1,
            (p2.1 : Fin r → ℤ) + (p1.1 : Fin r → ℤ)) = 1 :=
        le_antisymm (by rw [h1]; exact mul_le_one' hxq hz) (not_lt.1 hlt)
      have hp' : (p2.1 : Fin r → ℤ) + (p1.1 : Fin r → ℤ) ∈ faceExponents h := by
        rw [add_comm]; exact hp
      have h4 := h.face _ (coeff_mem_polytopeMonoid x p2) _ (coeff_mem_polytopeMonoid z p1) ((h.mem_iff _ _).2 ⟨hp', h3⟩)
      have h5 := (h.mem_iff _ _).1 h4
      exact absurd h5.2 (ne_of_lt (hx p2 h5.1))
    · rw [zero_mul, map_zero]; exact one_pos

theorem monomialIdealOutsideFace_le_idealOfSupportOutsideFace (h : IsVerticalFace vk t s₀ F) : monomialIdealOutsideFace (vk := vk) c d t F ≤ idealOfSupportOutsideFace c d h := by
  classical
  refine Ideal.span_le.2 ?_
  rintro x ⟨q, hq, -, hqF, hx⟩ p hp
  rw [hx, coeff_single, Finsupp.single_apply]
  split_ifs with he
  · subst he
    refine lt_of_le_of_ne (hq s₀) fun h1 => hqF ((h.mem_iff _ _).2 ⟨hp, h1⟩)
  · show vk ((0 : k) * _) < 1
    simp

def residueFieldToQuotient (c d : ℕ) (h : IsVerticalFace vk t s₀ F) : ResidueField vk →+* (integralMonomialAlgebra (vk := vk) c d t ⧸ monomialIdealOutsideFace (vk := vk) c d t F) :=
  Ideal.Quotient.lift (maximalIdeal vk) ((Ideal.Quotient.mk _).comp (algebraMap vk.integer (integralMonomialAlgebra (vk := vk) c d t))) (by
    intro a ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    by_cases h0 : a = 0
    · rw [h0, map_zero]; exact Ideal.zero_mem _
    have hev : ∀ s, valuationAt vk (t s) ((a : k), (0 : Fin r → ℤ)) = vk (a : k) := fun s => by
      show vk ((a : k) * (unitMonomial (t s) 0 : k)) = _
      rw [unitMonomial_zero, Units.val_one, mul_one]
    refine Ideal.subset_span ⟨((a : k), 0), fun s => ?_, fun h1 => h0 (Subtype.ext h1), fun hF => ?_, rfl⟩
    · exact (hev s).le.trans a.2
    · have h1 := h.unit _ hF
      rw [hev] at h1
      exact absurd h1 (ne_of_lt ha))

abbrev FaceMonomialIndex (c d : ℕ) (h : IsVerticalFace vk t s₀ F) := faceExponents h × ((Fin c ⊕ Fin d) →₀ ℕ)
def toMonomialIndex (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) : MonomialIndex r c d := (⟨p.1, trivial⟩, p.2)
theorem toMonomialIndex_injective (h : IsVerticalFace vk t s₀ F) : Function.Injective (toMonomialIndex (c := c) (d := d) h) := by
  rintro ⟨a, v⟩ ⟨a', v'⟩ he
  have h1 : (a : Fin r → ℤ) = a' := congrArg (fun z : MonomialIndex r c d => (z.1 : Fin r → ℤ)) he
  have h2 : v = v' := congrArg Prod.snd he
  rw [Subtype.ext h1, h2]

def normalizedMonomial (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) : integralMonomialAlgebra (vk := vk) c d t :=
  integralSingle t (toMonomialIndex h p) (((unitMonomial (t s₀) p.1)⁻¹ : kˣ) : k) (h.sub p.1.2)

def faceMonoidHom (c d : ℕ) (h : IsVerticalFace vk t s₀ F) : Multiplicative (FaceMonomialIndex c d h) →* (integralMonomialAlgebra (vk := vk) c d t ⧸ monomialIdealOutsideFace (vk := vk) c d t F) where
  toFun p := Ideal.Quotient.mk _ (normalizedMonomial h (Multiplicative.toAdd p))
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _)]
    congr 1
    refine Subtype.ext ?_
    show single (toMonomialIndex h 0) ((((unitMonomial (t s₀) ((0 : faceExponents h) : Fin r → ℤ))⁻¹ : kˣ) : k)) = 1
    rw [AddSubmonoid.coe_zero, unitMonomial_zero, inv_one, Units.val_one, one_def]; rfl
  map_mul' p q := by
    rw [← map_mul (Ideal.Quotient.mk _)]
    congr 1
    refine Subtype.ext ?_
    show single (toMonomialIndex h (Multiplicative.toAdd p + Multiplicative.toAdd q)) _ = single _ _ * single _ _
    rw [single_mul_single, ← Units.val_mul, ← mul_inv, ← unitMonomial_add]; rfl

def faceMonoidAlgebraToQuotient (c d : ℕ) (h : IsVerticalFace vk t s₀ F) : AddMonoidAlgebra (ResidueField vk) (FaceMonomialIndex c d h) →+* (integralMonomialAlgebra (vk := vk) c d t ⧸ monomialIdealOutsideFace (vk := vk) c d t F) :=
  liftNCRingHom (residueFieldToQuotient c d h) (faceMonoidHom c d h) fun _ _ => Commute.all _ _

theorem faceMonoidAlgebraToQuotient_single (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) (l : vk.integer) :
    faceMonoidAlgebraToQuotient c d h (single p (Ideal.Quotient.mk _ l)) = Ideal.Quotient.mk _ (algebraMap vk.integer (integralMonomialAlgebra (vk := vk) c d t) l * normalizedMonomial h p) := by
  rw [faceMonoidAlgebraToQuotient, liftNCRingHom_single, map_mul]; rfl

theorem coe_algebraMap_mul_normalizedMonomial (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) (l : vk.integer) :
    ((algebraMap vk.integer (integralMonomialAlgebra (vk := vk) c d t) l * normalizedMonomial h p : integralMonomialAlgebra (vk := vk) c d t) : AddMonoidAlgebra k (MonomialIndex r c d)) =
      single (toMonomialIndex h p) ((l : k) * (((unitMonomial (t s₀) p.1)⁻¹ : kˣ) : k)) := by
  show single 0 (l : k) * single (toMonomialIndex h p) _ = _
  rw [single_mul_single, zero_add]

def residueCoeff (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) (x : integralMonomialAlgebra (vk := vk) c d t) : ResidueField vk :=
  Ideal.Quotient.mk _ (⟨(x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff (toMonomialIndex h p) * (unitMonomial (t s₀) p.1 : k), coeff_mem_polytopeMonoid x (toMonomialIndex h p) s₀⟩ : vk.integer)

theorem residueCoeff_add (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) (x y : integralMonomialAlgebra (vk := vk) c d t) : residueCoeff h p (x + y) = residueCoeff h p x + residueCoeff h p y := by
  rw [residueCoeff, residueCoeff, residueCoeff, ← map_add]
  congr 1
  refine Subtype.ext ?_
  show ((x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff (toMonomialIndex h p) + (y : AddMonoidAlgebra k (MonomialIndex r c d)).coeff (toMonomialIndex h p)) * _ = _ * _ + _ * _
  rw [add_mul]

theorem residueCoeff_eq_zero_of_mem (h : IsVerticalFace vk t s₀ F) (p : FaceMonomialIndex c d h) (x : integralMonomialAlgebra (vk := vk) c d t) (hx : x ∈ idealOfSupportOutsideFace c d h) : residueCoeff h p x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (hx (toMonomialIndex h p) p.1.2)

theorem residueCoeff_algebraMap_mul_normalizedMonomial (h : IsVerticalFace vk t s₀ F) (p p' : FaceMonomialIndex c d h) (l : vk.integer) :
    residueCoeff h p (algebraMap vk.integer (integralMonomialAlgebra (vk := vk) c d t) l * normalizedMonomial h p') = (single p' (Ideal.Quotient.mk (maximalIdeal vk) l)).coeff p := by
  classical
  rw [coeff_single, Finsupp.single_apply, residueCoeff]
  split_ifs with he
  · subst he
    congr 1
    refine Subtype.ext ?_
    show (_ : AddMonoidAlgebra k (MonomialIndex r c d)).coeff _ * _ = (l : k)
    rw [coe_algebraMap_mul_normalizedMonomial, coeff_single, Finsupp.single_eq_same, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    show vk ((_ : AddMonoidAlgebra k (MonomialIndex r c d)).coeff _ * _) < 1
    rw [coe_algebraMap_mul_normalizedMonomial, coeff_single, Finsupp.single_eq_of_ne (fun h1 => he (toMonomialIndex_injective h h1).symm), zero_mul, map_zero]
    exact one_pos

theorem faceMonoidAlgebraToQuotient_injective (h : IsVerticalFace vk t s₀ F) : Function.Injective (faceMonoidAlgebraToQuotient c d h) := by
  have S : ∀ z : AddMonoidAlgebra (ResidueField vk) (FaceMonomialIndex c d h), ∃ X : integralMonomialAlgebra (vk := vk) c d t,
      faceMonoidAlgebraToQuotient c d h z = Ideal.Quotient.mk _ X ∧ ∀ p, residueCoeff h p X = z.coeff p := by
    intro z
    induction z using induction_linear with
    | zero => exact ⟨0, by simp, fun p => residueCoeff_eq_zero_of_mem h p 0 (Ideal.zero_mem _)⟩
    | add z w hz hw =>
      obtain ⟨X, hX, hXc⟩ := hz
      obtain ⟨Y, hY, hYc⟩ := hw
      exact ⟨X + Y, by rw [RingHom.map_add, RingHom.map_add, hX, hY], fun p => by rw [residueCoeff_add, hXc, hYc]; rfl⟩
    | single p b =>
      obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨_, faceMonoidAlgebraToQuotient_single h p l, fun p' => residueCoeff_algebraMap_mul_normalizedMonomial h p' p l⟩
  rw [RingHom.injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨X, hX, hXc⟩ := S z
  have hXI : X ∈ monomialIdealOutsideFace (vk := vk) c d t F := Ideal.Quotient.eq_zero_iff_mem.1 (hX.symm.trans hz)
  ext p
  rw [← hXc, residueCoeff_eq_zero_of_mem h p X (monomialIdealOutsideFace_le_idealOfSupportOutsideFace h hXI)]; rfl

theorem mk_integralSingle_mem_range (h : IsVerticalFace vk t s₀ F) (p : MonomialIndex r c d) (b : k) (hb : (b, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid vk t) :
    Ideal.Quotient.mk (monomialIdealOutsideFace (vk := vk) c d t F) (integralSingle t p b hb) ∈ (faceMonoidAlgebraToQuotient c d h).range := by
  by_cases hF : (b, (p.1 : Fin r → ℤ)) ∈ F
  · obtain ⟨h1, h2⟩ := (h.mem_iff _ _).1 hF
    refine ⟨single (⟨p.1, h1⟩, p.2) (Ideal.Quotient.mk _ ⟨b * (unitMonomial (t s₀) p.1 : k), h2.le⟩), ?_⟩
    rw [faceMonoidAlgebraToQuotient_single]
    congr 1
    refine Subtype.ext ?_
    rw [coe_algebraMap_mul_normalizedMonomial]
    show single _ (b * (unitMonomial (t s₀) p.1 : k) * (((unitMonomial (t s₀) p.1)⁻¹ : kˣ) : k)) = single p b
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]; rfl
  · by_cases h0 : b = 0
    · have : integralSingle (vk := vk) t p b hb = 0 := Subtype.ext (by show single p b = 0; rw [h0, single_zero])
      rw [this, map_zero]; exact Subring.zero_mem _
    · have hmem : integralSingle (vk := vk) t p b hb ∈ monomialIdealOutsideFace (vk := vk) c d t F := by
        have e1 : integralSingle (vk := vk) t p b hb = integralSingle t ((0 : (⊤ : AddSubmonoid (Fin r → ℤ))), p.2) 1 Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid * integralSingle t (p.1, 0) b hb := by
          refine Subtype.ext ?_
          show single p b = single _ _ * single _ _
          rw [single_mul_single, one_mul]
          congr 1
          exact Prod.ext (zero_add _).symm (add_zero _).symm
        rw [e1]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(b, p.1), hb, h0, hF, rfl⟩)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem]; exact Subring.zero_mem _

theorem faceMonoidAlgebraToQuotient_surjective (h : IsVerticalFace vk t s₀ F) : Function.Surjective (faceMonoidAlgebraToQuotient c d h) := by
  classical
  intro w
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hx : x = ∑ p ∈ (x : AddMonoidAlgebra k (MonomialIndex r c d)).coeff.support, integralSingle t p _ (coeff_mem_polytopeMonoid x p) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_coeff_single (x : AddMonoidAlgebra k (MonomialIndex r c d))).symm
  have : Ideal.Quotient.mk (monomialIdealOutsideFace (vk := vk) c d t F) x ∈ (faceMonoidAlgebraToQuotient c d h).range := by
    rw [hx, RingHom.map_finsetSum]
    exact Subring.sum_mem _ fun p _ => mk_integralSingle_mem_range h p _ _
  exact this

theorem isDomain_and_isIntegrallyClosed_quotient (h : IsVerticalFace vk t s₀ F) :
    IsDomain (integralMonomialAlgebra (vk := vk) c d t ⧸ monomialIdealOutsideFace (vk := vk) c d t F) ∧ IsIntegrallyClosed (integralMonomialAlgebra (vk := vk) c d t ⧸ monomialIdealOutsideFace (vk := vk) c d t F) := by
  obtain ⟨hD, hIC⟩ := isDomain_isIntegrallyClosed_supportedIn (k := ResidueField vk) (Fintype.card (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.CoordIndex r c d))
    (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.CoordIndex r c d)).symm).toAddEquiv
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.productMonoidImage c d (faceExponents h)) (isBoundedSaturated_productMonoidImage c d h)
  have e2 : AddMonoidAlgebra (ResidueField vk) (FaceMonomialIndex c d h) ≃ₐ[ResidueField vk] Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.supportedIn (k := ResidueField vk) (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.productMonoidImage c d (faceExponents h)) :=
    (AlgEquiv.ofInjective (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.mapExponentEmbedding (k := ResidueField vk) (c := c) (d := d) (faceExponents h))
      (fun a b h => mapDomain_injective (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.exponentEmbedding_injective _) h)).trans
      (Subalgebra.equivOfEq _ _ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.range_mapExponentEmbedding _))
  let E := e2.symm.toRingEquiv.trans (RingEquiv.ofBijective (faceMonoidAlgebraToQuotient c d h) ⟨faceMonoidAlgebraToQuotient_injective h, faceMonoidAlgebraToQuotient_surjective h⟩)
  exact ⟨E.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E⟩

end Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient
