import Desingularization.SemistableReduction.WeightedGaussCompletion.ClosedUnitBallEvaluation
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem coeffsMem_map_subfield_subtype (H : Subfield K) (P : H[X]) : CoeffsMem H (P.map H.subtype) := coeffsMem_map_subtype H P

theorem eval_map_subtype_eq_aeval (H : Subfield K) (P : H[X]) (x : K) : (P.map H.subtype).eval x = aeval x P := by
  rw [eval_map, aeval_def]; rfl

structure ConjugateRootData (HH : Subfield K) (θ θ' : K) (μH : HH[X]) (E : HH ≃+* HH) : Prop where
  int : IsIntegral (residueSubfield HH) (residue θ)
  mon : μH.Monic
  deg : μH.natDegree = (minpoly (residueSubfield HH) (residue θ)).natDegree
  root : aeval θ μH = 0
  root' : aeval θ' (μH.map E.toRingHom) = 0
  le1 : ‖θ‖ ≤ 1
  le1' : ‖θ'‖ ≤ 1
  res' : residue θ' = residue θ
  iso : ∀ x, ‖(E x : K)‖ = ‖(x : K)‖
  mem' : θ' ∈ HH ⊔ Subfield.closure {θ}
  mem : θ ∈ HH ⊔ Subfield.closure {θ'}

variable {HH : Subfield K} {θ θ' : K} {μH : HH[X]} {E : HH ≃+* HH}

theorem ConjugateRootData.norm_coeff_le_norm_aeval_root (X : ConjugateRootData HH θ θ' μH E) {P : HH[X]} (hP : P.degree < μH.natDegree) (i : ℕ) :
    ‖(P.coeff i : K)‖ ≤ ‖aeval θ P‖ := by
  have := norm_coeff_le_norm_eval HH X.int X.le1 rfl (F := P.map HH.subtype) (coeffsMem_map_subfield_subtype HH P)
    (by rw [degree_map, ← X.deg]; exact hP) i
  rwa [coeff_map, eval_map_subtype_eq_aeval] at this

theorem ConjugateRootData.norm_coeff_le_norm_aeval_conjRoot (X : ConjugateRootData HH θ θ' μH E) {P : HH[X]} (hP : P.degree < μH.natDegree) (i : ℕ) :
    ‖(P.coeff i : K)‖ ≤ ‖aeval θ' P‖ := by
  have := norm_coeff_le_norm_eval HH X.int X.le1' X.res' (F := P.map HH.subtype) (coeffsMem_map_subfield_subtype HH P)
    (by rw [degree_map, ← X.deg]; exact hP) i
  rwa [coeff_map, eval_map_subtype_eq_aeval] at this

theorem ConjugateRootData.dvd_of_aeval_eq_zero (X : ConjugateRootData HH θ θ' μH E) {P : HH[X]} (h : aeval θ P = 0) : μH ∣ P := by
  rw [← modByMonic_eq_zero_iff_dvd X.mon]
  have hd : (P %ₘ μH).degree < μH.natDegree := by
    rw [← degree_eq_natDegree X.mon.ne_zero]; exact degree_modByMonic_lt _ X.mon
  have h0 : aeval θ (P %ₘ μH) = 0 := by
    have e := modByMonic_add_div P μH
    rw [← e, map_add, map_mul, X.root, zero_mul, add_zero] at h
    exact h
  ext i
  have := X.norm_coeff_le_norm_aeval_root hd i
  rw [h0, norm_zero] at this
  rw [coeff_zero]; have h := norm_le_zero_iff.1 this; exact_mod_cast h

noncomputable def ConjugateRootData.evalConjHom (_ : ConjugateRootData HH θ θ' μH E) : HH[X] →+* K :=
  (Polynomial.aeval θ').toRingHom.comp (Polynomial.mapRingHom E.toRingHom)

theorem ConjugateRootData.evalConjHom_apply (X : ConjugateRootData HH θ θ' μH E) (P : HH[X]) :
    X.evalConjHom P = aeval θ' (P.map E.toRingHom) := rfl

theorem ConjugateRootData.evalConjHom_eq_of_aeval_eq (X : ConjugateRootData HH θ θ' μH E) {P Q : HH[X]} (h : aeval θ P = aeval θ Q) :
    X.evalConjHom P = X.evalConjHom Q := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  obtain ⟨T, hT⟩ := X.dvd_of_aeval_eq_zero h
  rw [hT, map_mul, X.evalConjHom_apply μH, X.root', zero_mul]

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
