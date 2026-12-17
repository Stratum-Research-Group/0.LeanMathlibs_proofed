import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientByPowSubBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SpectrumMulLeft
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues
open MvPolynomial Polynomial

universe u

section
variable {B : Type u} [CommRing B] [IsDomain B]

theorem exists_eq_prod_X_sub_C_of_monic (hB : ∀ f : B[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0) :
    ∀ (d : ℕ) (f : B[X]), f.Monic → f.natDegree = d → ∃ l : Fin d → B, f = ∏ k, (Polynomial.X - Polynomial.C (l k)) := by
  intro d
  induction d with
  | zero =>
    intro f hf hd
    exact ⟨Fin.elim0, by rw [Finset.univ_eq_empty, Finset.prod_empty]; exact Polynomial.eq_one_of_monic_natDegree_zero hf hd⟩
  | succ d ih =>
    intro f hf hd
    obtain ⟨x, hx⟩ := hB f hf (by omega)
    have hfac := (mul_divByMonic_eq_iff_isRoot (p := f) (a := x)).2 hx
    set g := f /ₘ (Polynomial.X - Polynomial.C x)
    have hg : g.Monic := (monic_X_sub_C x).of_mul_monic_left (by rw [hfac]; exact hf)
    have hgd : g.natDegree = d := by
      rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C, hd]; rfl
    obtain ⟨l, hl⟩ := ih g hg hgd
    refine ⟨Fin.cons x l, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]
    rw [← hl, hfac]

theorem exists_eq_of_eval_map_prod_eq_zero {K : Type u} [CommRing K] [IsDomain K] (ι : B →+* K) {d : ℕ} (l : Fin d → B) (z : K)
    (hz : ((∏ k, (Polynomial.X - Polynomial.C (l k))).map ι).eval z = 0) : ∃ k, z = ι (l k) := by
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨k, -, hk⟩ := hz
  refine ⟨k, ?_⟩
  simpa [sub_eq_zero] using hk

end

theorem map_eval_eq_eval_map {B K : Type*} [CommRing B] [CommRing K] {n : ℕ} (ι : B →+* K) (θ : Fin n → B)
    (F : MvPolynomial (Fin n) B) :
    ι (MvPolynomial.eval θ F) = MvPolynomial.eval (fun i => ι (θ i)) (MvPolynomial.map ι F) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  rfl

theorem exists_X_pow_sub_C_eq_prod {B : Type u} [CommRing B] [IsDomain B]
    (hB : ∀ f : B[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0) (q : ℕ) [NeZero q] (b : B) :
    ∃ l : Fin q → B, (Polynomial.X ^ q - Polynomial.C b : B[X]) = ∏ k, (Polynomial.X - Polynomial.C (l k)) :=
  exists_eq_prod_X_sub_C_of_monic hB q _ (monic_X_pow_sub_C b (NeZero.ne q)) (natDegree_X_pow_sub_C _)

theorem exists_charpoly_mulMatrix_eq_prod_X_sub_eval {B : Type u} [CommRing B] [IsDomain B]
    (hB : ∀ f : B[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0) {n q : ℕ} [NeZero q]
    (t : Fin n → B) (F : MvPolynomial (Fin n) B) :
    ∃ l : Fin (Fintype.card (Fin n → Fin q)) → B,
      (mulMatrix q t F).charpoly = ∏ k, (Polynomial.X - Polynomial.C (l k)) ∧
      (∀ k, ∃ θ : Fin n → B, (∀ i, θ i ^ q = t i) ∧ MvPolynomial.eval θ F = l k) ∧
      (∀ θ : Fin n → B, (∀ i, θ i ^ q = t i) → ∃ k, l k = MvPolynomial.eval θ F) := by
  classical
  set P := (mulMatrix q t F).charpoly with hP
  obtain ⟨l, hl⟩ := exists_eq_prod_X_sub_C_of_monic hB _ P (Matrix.charpoly_monic _) (Matrix.charpoly_natDegree_eq_dim _)
  refine ⟨l, hl, ?_⟩
  let K := AlgebraicClosure (FractionRing B)
  let ι : B →+* K := (algebraMap (FractionRing B) K).comp (algebraMap B (FractionRing B))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing B) K).injective.comp (IsFractionRing.injective B (FractionRing B))
  set tK : Fin n → K := fun i => ι (t i) with htK
  set FK := MvPolynomial.map ι F with hFK
  have := Module.Finite.of_basis (quotientBasis q tK)
  have hPK : P.map ι = (LinearMap.mulLeft K (quotientMk q tK FK)).charpoly := by
    rw [charpoly_mulLeft, hP, ← Matrix.charpoly_map, mulMatrix_map]
  have hEP := charpolyRootIffAlgHomEval K (MvPolynomial (Fin n) K ⧸ idealXPowSub q tK) (quotientMk q tK FK)
  have hPl : ∀ z : K, (P.map ι).IsRoot z → ∃ k, z = ι (l k) := fun z hz =>
    exists_eq_of_eval_map_prod_eq_zero ι l z (by rw [← hl]; exact hz)
  constructor
  · intro k
    have hr : (P.map ι).IsRoot (ι (l k)) := by
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, hl, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp), map_zero]
    rw [hPK, hEP] at hr
    obtain ⟨ψ, hψ⟩ := hr
    obtain ⟨hpow, hev⟩ := pow_apply_quotientMk_X_and_apply_eq_aeval tK ψ
    have hθ : ∀ i, ∃ θi : B, θi ^ q = t i ∧ ψ (quotientMk q tK (MvPolynomial.X i)) = ι θi := by
      intro i
      obtain ⟨li, hli⟩ := exists_X_pow_sub_C_eq_prod hB q (t i)
      obtain ⟨k', hk'⟩ := exists_eq_of_eval_map_prod_eq_zero ι li (ψ (quotientMk q tK (MvPolynomial.X i))) (by
        rw [← hli, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hpow, sub_self])
      refine ⟨li k', ?_, hk'⟩
      have h0 : (Polynomial.X ^ q - Polynomial.C (t i) : B[X]).eval (li k') = 0 := by
        rw [hli, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k') (by simp)
      simpa [sub_eq_zero] using h0
    choose θ hθq hθψ using hθ
    refine ⟨θ, hθq, hι ?_⟩
    rw [map_eval_eq_eval_map, ← hψ, hev, MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self]
    show _ = MvPolynomial.eval _ FK
    have hf : (fun i => ψ (quotientMk q tK (MvPolynomial.X i))) = fun i => ι (θ i) := funext hθψ
    rw [hf]
  · intro θ hθ
    have hθK : ∀ i, (fun i => ι (θ i)) i ^ q = tK i := fun i => by simp only [htK, ← map_pow, hθ]
    have hr : (LinearMap.mulLeft K (quotientMk q tK FK)).charpoly.IsRoot (ι (MvPolynomial.eval θ F)) := by
      rw [hEP]
      refine ⟨liftEvalOfPowEq tK _ hθK, ?_⟩
      rw [liftEvalOfPowEq_quotientMk, MvPolynomial.aeval_eq_eval₂Hom, Algebra.algebraMap_self, map_eval_eq_eval_map]
      rfl
    rw [← hPK] at hr
    obtain ⟨k, hk⟩ := hPl _ hr
    exact ⟨k, (hι hk).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsPolynomialApproximatingTiltValues
