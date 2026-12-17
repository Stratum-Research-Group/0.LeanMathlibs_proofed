import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusCoaction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.GradedNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization (RationalFunctionField laurentMonomial laurentMonomial_add laurentMonomial_zero laurentMonomial_ne_zero algebraMap_monomial constDegree degreeToExp expToDegree_degreeToExp expToDegree_inj expToDegree)
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

instance instGradedMonoidPiece : SetLike.GradedMonoid G.pc where
  one_mem := G.one
  mul_mem := fun i i' _ _ hx hy => G.mul i i' _ _ hx hy

abbrev GradedDirectSum := ⨁ l, G.pc l

def coeRingHom : GradedDirectSum G →+* K := DirectSum.coeRingHom G.pc

theorem coeRingHom_of (l : Fin j → ℤ) (y : G.pc l) : coeRingHom G (of (fun l => G.pc l) l y) = y :=
  DirectSum.coeRingHom_of _ _ _

theorem coeRingHom_injective : Function.Injective (coeRingHom G) := by
  have e : ∀ x, coeRingHom G x = DirectSum.coeLinearMap G.pc x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l y => rw [coeRingHom_of, coeLinearMap_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hinj : Function.Injective (DirectSum.coeLinearMap G.pc) := G.indep.dfinsupp_lsum_injective
  intro x y h
  apply hinj
  rw [← e, ← e, h]

theorem exists_coeRingHom_eq_of_mem_iSup {x : K} (hx : x ∈ ⨆ l, G.pc l) : ∃ r, coeRingHom G r = x := by
  refine Submodule.iSup_induction G.pc (motive := fun x => ∃ r, coeRingHom G r = x) hx
    (fun l x hx => ⟨of (fun l => G.pc l) l ⟨x, hx⟩, coeRingHom_of _ _ _⟩) ⟨0, map_zero _⟩ ?_
  rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

theorem coe_apply_mem_of_isHomogeneous {A : Subalgebra k K} (hA : G.IsHomogeneous A) (r : GradedDirectSum G) (hr : coeRingHom G r ∈ A) (a : Fin j → ℤ) :
    ((r a : G.pc a) : K) ∈ A := by
  classical
  have h1 := hA (show coeRingHom G r ∈ Subalgebra.toSubmodule A from hr)
  obtain ⟨f, hf, hfr⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  set r' : GradedDirectSum G := ∑ l ∈ f.support, of (fun l => G.pc l) l ⟨f l, (Submodule.mem_inf.1 (hf l)).1⟩ with hr'
  have e : r' = r := by
    apply coeRingHom_injective G
    rw [← hfr, hr', map_sum]
    exact Finset.sum_congr rfl fun l _ => coeRingHom_of G l _
  rw [← e, hr', DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  by_cases hl : l = a
  · subst hl
    rw [DirectSum.of_eq_same]
    exact (Submodule.mem_inf.1 (hf l)).2
  · rw [DirectSum.of_eq_of_ne l a _ (Ne.symm hl)]
    exact A.zero_mem

theorem coeRingHom_eq_sum (r : GradedDirectSum G) [∀ (i : Fin j → ℤ) (x : G.pc i), Decidable (x ≠ 0)] :
    coeRingHom G r = ∑ a ∈ r.support, ((r a : G.pc a) : K) := by
  conv_lhs => rw [← DirectSum.sum_support_of r]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => coeRingHom_of G a _

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} :
    x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

noncomputable def pieceMulMonomial (l : Fin j → ℤ) : G.pc l →+ RationalFunctionField K j :=
  AddMonoidHom.mk' (fun y => algebraMap (MvPolynomial (Fin j) K) _ (C (y : K)) * laurentMonomial l) (fun a b => by
    simp only [Submodule.coe_add, map_add, add_mul])

noncomputable def coaction : GradedDirectSum G →+* RationalFunctionField K j :=
  DirectSum.toSemiring (pieceMulMonomial G) (by simp [pieceMulMonomial, laurentMonomial_zero]) (fun {l l'} ai aj => by
    simp only [pieceMulMonomial, AddMonoidHom.mk'_apply, SetLike.coe_gMul, map_mul, laurentMonomial_add]; ring)

theorem coaction_of (l : Fin j → ℤ) (y : G.pc l) :
    coaction G (of (fun l => G.pc l) l y) = algebraMap (MvPolynomial (Fin j) K) _ (C (y : K)) * laurentMonomial l :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem coe_of_apply (a l : Fin j → ℤ) (y : G.pc a) :
    (((of (fun l => G.pc l) a y) l : G.pc l) : K) = if a = l then (y : K) else 0 := by
  by_cases h : a = l
  · subst h; simp [DirectSum.of_eq_same]
  · simp [DirectSum.of_apply, h]

open Classical in
noncomputable def negDegreeBound (r : GradedDirectSum G) : ℕ := r.support.sup (fun l => Finset.univ.sup (fun i => (-(l i)).toNat))

open Classical in
theorem neg_negDegreeBound_le (r : GradedDirectSum G) {l : Fin j → ℤ} (hl : l ∈ r.support) (i : Fin j) : -(negDegreeBound G r : ℤ) ≤ l i := by
  have h1 : (-(l i)).toNat ≤ negDegreeBound G r :=
    le_trans (Finset.le_sup (f := fun i => (-(l i)).toNat) (Finset.mem_univ i))
      (Finset.le_sup (f := fun l : Fin j → ℤ => Finset.univ.sup (fun i => (-(l i)).toNat)) hl)
  have h2 : -(l i) ≤ ((-(l i)).toNat : ℤ) := Int.self_le_toNat _
  omega

theorem exists_mvPolynomial_coaction_sum_eq (M : ℕ) (s : Finset (Fin j → ℤ)) (c : (l : Fin j → ℤ) → G.pc l)
    (hM : ∀ l ∈ s, ∀ i, -(M : ℤ) ≤ l i) :
    ∃ p : MvPolynomial (Fin j) K, algebraMap _ (RationalFunctionField K j) p = laurentMonomial (constDegree M) * coaction G (∑ l ∈ s, of _ l (c l)) ∧
      (∀ m, p.coeff m = (((∑ l ∈ s, of (fun l => G.pc l) l (c l)) (expToDegree m - constDegree M) : G.pc _) : K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun m => by simp⟩
  | insert a s has ih =>
    obtain ⟨p, h1, h2⟩ := ih fun l hl => hM l (Finset.mem_insert_of_mem hl)
    have ha : ∀ i, 0 ≤ (a + (constDegree M : Fin j → ℤ)) i := fun i => by
      have := hM a (Finset.mem_insert_self a s) i; simp only [Pi.add_apply, constDegree]; omega
    refine ⟨monomial (degreeToExp (a + constDegree M)) ((c a : G.pc a) : K) + p, ?_, fun m => ?_⟩
    · rw [map_add, h1, Finset.sum_insert has, map_add, mul_add, algebraMap_monomial, expToDegree_degreeToExp ha, coaction_of, laurentMonomial_add]
      ring
    · rw [MvPolynomial.coeff_add_apply, h2, Finset.sum_insert has, DirectSum.add_apply, Submodule.coe_add, coeff_monomial,
        coe_of_apply]
      congr 1
      by_cases h : a = expToDegree m - constDegree M
      · rw [if_pos h, if_pos]
        apply expToDegree_inj; rw [expToDegree_degreeToExp ha, h]; abel
      · rw [if_neg h, if_neg]
        intro e; apply h; rw [← e, expToDegree_degreeToExp ha]; abel

open Classical in
theorem exists_mvPolynomial_coaction_eq (r : GradedDirectSum G) (M : ℕ) (hM : ∀ l ∈ r.support, ∀ i, -(M : ℤ) ≤ l i) :
    ∃ p : MvPolynomial (Fin j) K, algebraMap _ (RationalFunctionField K j) p = laurentMonomial (constDegree M) * coaction G r ∧
      (∀ m, p.coeff m = ((r (expToDegree m - constDegree M) : G.pc _) : K)) := by
  have := exists_mvPolynomial_coaction_sum_eq G M r.support (fun l => r l) hM
  rwa [DirectSum.sum_support_of] at this

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.GradedNormalization
