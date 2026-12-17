import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ResidueSubfield
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : ReductionSetting p η n n' j) (E : FieldExtensionData k P) [LinearOrder (Fin n ⊕ Fin n')]

lemma sup_norm_perturbation_le : T.K' ⊔ η.fieldRange.toSubfield ≤ T.KK :=
  sup_le T.le₂ (by rintro _ ⟨h, rfl⟩; exact T.L_le h)

def IsAdmissiblePrime : Subring T.KK where
  carrier := {x | ‖(x : P)‖ ≤ 1}
  mul_mem' := fun hx hy => norm_mul_le_one hx hy
  add_mem' := fun hx hy => norm_add_le_one hx hy
  one_mem' := by show ‖((1 : T.KK) : P)‖ ≤ 1; simp
  zero_mem' := by show ‖((0 : T.KK) : P)‖ ≤ 1; simp
  neg_mem' := fun {x} hx => by
    show ‖((-x : T.KK) : P)‖ ≤ 1; rw [Subfield.coe_neg, norm_neg]; exact hx

noncomputable def rootHom : IsAdmissiblePrime T →+* valuationRing (Fin n ⊕ Fin n') E.Q where
  toFun x := root T E x
  map_one' := residue_one T E
  map_mul' x y := residue_mul T E x.2 y.2
  map_zero' := residue_zero T E
  map_add' x y := residue_add T E x.2 y.2

def IsAdmissibleIdeal : IsAdmissiblePrime T →+* P := T.KK.subtype.comp (IsAdmissiblePrime T).subtype

theorem exists_primitive_element_of_separable (a : valuationRing (Fin n ⊕ Fin n') E.Q)
    (ha : a ∈ residueSubfield T E (T.K' ⊔ η.fieldRange.toSubfield) (sup_norm_perturbation_le T))
    (hsep : IsSeparable (residueSubfield T E T.K' T.le₂) a) : a ∈ residueSubfield T E T.K' T.le₂ := by
  obtain ⟨x, hxL, hx, rfl⟩ := ha
  set k₀ := residueSubfield T E T.K' T.le₂
  set g := minpoly k₀ (root T E x)
  have hc : ∀ i, ∃ y : IsAdmissiblePrime T, ((y : T.KK) : P) ∈ T.K' ∧ rootHom T E y = ((g.coeff i : k₀) : _) := by
    intro i
    obtain ⟨y, hyK, hy, hyr⟩ := (g.coeff i).2
    exact ⟨⟨y, hy⟩, hyK, hyr⟩
  choose c hcK hcr using hc
  set N := g.natDegree + 1
  set GK : Polynomial (IsAdmissiblePrime T) := ∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i
  set G : Polynomial P := GK.map (IsAdmissibleIdeal T)
  have hGc : ∀ i, G.coeff i ∈ T.K' ∧ ‖G.coeff i‖ ≤ 1 := by
    intro i
    simp only [G, GK, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs
    · exact ⟨hcK i, (c i).2⟩
    · simp
  have hGm : GK.map (rootHom T E) = g.map (algebraMap k₀ _) := by
    conv_rhs => rw [g.as_sum_range_C_mul_X_pow]
    simp only [GK, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, hcr]
    rfl
  set xO : IsAdmissiblePrime T := ⟨x, hx⟩
  have hev : ∀ Q : Polynomial (IsAdmissiblePrime T), (Q.map (IsAdmissibleIdeal T)).eval (x : P) = IsAdmissibleIdeal T (Q.eval xO) := by
    intro Q; rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (IsAdmissibleIdeal T) xO
  have hrt : ∀ Q : Polynomial (IsAdmissiblePrime T), rootHom T E (Q.eval xO) = (Q.map (rootHom T E)).eval (root T E x) := by
    intro Q; rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (rootHom T E) xO).symm
  have hsepg : g.Separable := hsep
  have h0 : Polynomial.aeval (root T E x) g = 0 := minpoly.aeval _ _
  have h1 := hsepg.aeval_derivative_ne_zero h0
  have hG0 : ‖G.eval (x : P)‖ < 1 := by
    rw [hev]
    have e := hrt GK
    rw [hGm, Polynomial.eval_map_algebraMap, h0] at e
    exact (residue_eq_zero_iff T E (GK.eval xO).2).1 e
  have hG1 : ‖(Polynomial.derivative G).eval (x : P)‖ = 1 := by
    rw [Polynomial.derivative_map, hev]
    have e := hrt (Polynomial.derivative GK)
    rw [← Polynomial.derivative_map, hGm, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap] at e
    refine le_antisymm (Polynomial.eval (xO) (Polynomial.derivative GK)).2 (not_lt.1 fun hl => h1 ?_)
    rw [← e]; exact (residue_eq_zero_iff T E (Polynomial.eval xO (Polynomial.derivative GK)).2).2 hl
  obtain ⟨c0, hc0, hxc⟩ := T.prim (x : P) hxL G hGc hx hG0 hG1
  have hc0n : ‖c0‖ ≤ 1 := by
    have : c0 = (x : P) - ((x : P) - c0) := by ring
    rw [this, sub_eq_add_neg]
    exact norm_add_le_one hx (by rw [norm_neg]; exact hxc.le)
  rw [residue_eq_of_norm_sub_lt T E (y := ⟨c0, T.le₂ hc0⟩) hx hc0n hxc]
  exact mem_residueSubring T E T.le₂ hc0 hc0n

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
