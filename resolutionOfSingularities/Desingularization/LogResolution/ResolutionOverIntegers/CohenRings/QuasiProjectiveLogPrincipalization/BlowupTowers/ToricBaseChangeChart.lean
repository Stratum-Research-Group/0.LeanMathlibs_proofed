import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToroidalChartOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricChartOfBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ExponentCone
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant.LogCoordinateCone
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra (adjoinInv)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant (nonnegOrthant)
universe u

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂] {p : ℕ}
  {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)

noncomputable def coordinateValue (i : Fin c.n) : K := ((c.xA i : c.A) : K)

theorem prod_eq_prod_logCoord {M : Type*} [CommMonoid M] (f : Fin c.n → M) (hf : ∀ i, i ∉ c.C.xs → f i = 1) :
    ∏ i, f i = ∏ j, f (logCoord c.C.xs j) := by
  rw [← Finset.prod_subset (Finset.subset_univ c.C.xs) (fun i _ hi => hf i hi), ← Finset.prod_coe_sort c.C.xs]
  exact (Equiv.prod_comp c.C.xs.equivFin.symm (fun i : c.C.xs => f i)).symm

theorem coordinateValue_ne_zero [FaithfulSMul Λ K] [CharZero Λ] [Fact p.Prime] {i : Fin c.n} (hi : i ∈ c.C.xs) : coordinateValue c i ≠ 0 := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.chartCoord_ne_zero (K₂ := K) c i hi
  simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation.chartCoord, coordinateValue] using this

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [CharZero Λ] {p : ℕ} [Fact p.Prime]
  {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)

noncomputable def logCoordinateUnit (j : Fin c.C.xs.card) : Kˣ := Units.mk0 (coordinateValue c (logCoord c.C.xs j)) (coordinateValue_ne_zero c (logCoord_mem _ j))

noncomputable def unitOfNeZero (T : K₂) (hT : T ≠ 0) : Fin 1 → K₂ˣ := fun _ => Units.mk0 T hT

theorem unitMonomial_zsmul {n : ℕ} {L : Type u} [Field L] (e : Fin n → Lˣ) (m : ℤ) (a : Fin n → ℤ) :
    unitMonomial e (m • a) = unitMonomial e a ^ m := by
  unfold unitMonomial
  rw [← Units.val_zpow_eq_zpow_val, ← Finset.prod_zpow]
  congr 2
  funext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem unitMonomial_sum {n : ℕ} {L : Type u} [Field L] (e : Fin n → Lˣ) {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    unitMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, unitMonomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitMonomial]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, unitMonomial_add, ih]

theorem unitMonomial_restrictExponent (T : K₂) (hT : T ≠ 0) (z : (Fin c.n → ℤ) × ℤ) (hz : IsSupportedOnLogCoords c.C.xs z) :
    unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT)) (restrictExponent c.C.xs z) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T z := by
  have e1 : restrictExponent c.C.xs z = Fin.append (fun j => z.1 (logCoord c.C.xs j)) (fun _ => z.2) := rfl
  rw [e1, appendUnits, unitMonomial_append (algebraMap K K₂)]
  have e2 : unitMonomial (unitOfNeZero T hT) (fun _ => z.2) = T ^ z.2 := by simp [unitMonomial, unitOfNeZero]
  rw [e2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial]
  congr 1
  rw [prod_eq_prod_logCoord c (fun i => chartCoord c i ^ z.1 i) (fun i hi => by simp [hz i hi])]
  simp only [unitMonomial, logCoordinateUnit, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_prod, map_zpow₀]
  rfl

theorem boundaryMonomial_eq_unitMonomial (T : K₂) (hT : T ≠ 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c = unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT)) (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0) := by
  have e1 : (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0 : Fin (c.C.xs.card + 1) → ℤ) =
      restrictExponent c.C.xs ((fun i => (c.C.α i : ℤ)), 0) := rfl
  rw [e1, unitMonomial_restrictExponent c T hT _ (fun i hi => by simp [c.C.α_zero i hi]), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial, zpow_zero, mul_one,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial]
  simp only [zpow_natCast, map_prod, map_pow]
  push_cast
  rfl

theorem zpow_mem_of_inv_mem {B : Subalgebra Λ K₂} {x : K₂} (hx : x ∈ B) (hx' : x⁻¹ ∈ B) (m : ℤ) : x ^ m ∈ B := by
  rcases Int.eq_nat_or_neg m with ⟨N, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem hx N
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hx' N

variable {s k : ℕ} (q : Fin s → (Fin c.n → ℤ) × ℤ) (w : Fin k → (Fin c.n → ℤ) × ℤ)

theorem adjoinMonomials_coneSubmonoid_eq_monomialAlgebra (T : K₂) (hT : T ≠ 0) (hq : ∀ l, IsSupportedOnLogCoords c.C.xs (q l)) (hw : ∀ m, IsSupportedOnLogCoords c.C.xs (w m)) :
    adjoinMonomials c.A (coneSubmonoid (fun l => restrictExponent c.C.xs (q l)) (fun m => restrictExponent c.C.xs (w m))) (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT)) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w := by
  have hchq : ∀ l, unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT)) (restrictExponent c.C.xs (q l)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (q l) := fun l =>
    unitMonomial_restrictExponent c T hT _ (hq l)
  have hchw : ∀ m, unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT)) (restrictExponent c.C.xs (w m)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w m) := fun m =>
    unitMonomial_restrictExponent c T hT _ (hw m)
  have hchw' : ∀ m, unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT)) (restrictExponent c.C.xs (-w m)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (-w m) := fun m =>
    unitMonomial_restrictExponent c T hT _ (fun i hi => by simp [hw m i hi])
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro f (hf | ⟨z, ⟨uv, h0, rfl⟩, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hf
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, rfl⟩)))
    · rw [SetLike.mem_coe, intCombination, unitMonomial_add, unitMonomial_sum, unitMonomial_sum]
      refine mul_mem (prod_mem fun l _ => ?_) (prod_mem fun m _ => ?_)
      · rw [unitMonomial_zsmul, hchq, ← Int.toNat_of_nonneg (h0 l), zpow_natCast]
        exact pow_mem (show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (q l) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w from
          Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))) _
      · rw [unitMonomial_zsmul, hchw]
        refine zpow_mem_of_inv_mem (show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w m) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w from
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, rfl⟩))) ?_ _
        rw [← hchw, ← unitMonomial_neg, ← map_neg, hchw']
        exact (show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (-w m) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w from Algebra.subset_adjoin (Or.inr ⟨m, rfl⟩))
  · refine Algebra.adjoin_le ?_
    rintro f (((⟨a, rfl⟩ | ⟨l, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨_, cone_generator_mem_coneSubmonoid _ _ l, (hchq l).symm⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, by simpa using zsmul_lattice_generator_mem_coneSubmonoid _ _ m 1, (hchw m).symm⟩)
    · refine Algebra.subset_adjoin (Or.inr ⟨restrictExponent c.C.xs (-w m), ?_, (hchw' m).symm⟩)
      rw [map_neg]
      simpa using zsmul_lattice_generator_mem_coneSubmonoid (fun l => restrictExponent c.C.xs (q l)) (fun m => restrictExponent c.C.xs (w m)) m (-1)

end

section

theorem isNoetherianRing_punit : IsNoetherianRing PUnit.{u+1} :=
  ⟨fun I => ⟨∅, by ext x; rw [Subsingleton.elim x 0]; exact ⟨fun _ => I.zero_mem, fun _ => Submodule.zero_mem _⟩⟩⟩

theorem isAdicComplete_punit (I : Ideal PUnit.{u+1}) : IsAdicComplete I PUnit.{u+1} :=
  { haus' := fun x _ => Subsingleton.elim x 0
    prec' := fun f _ => ⟨0, fun _ => show Submodule.Quotient.mk _ = Submodule.Quotient.mk _ from
      congrArg _ (Subsingleton.elim _ _)⟩ }

theorem subsingleton_quotient_punit (I : Ideal PUnit.{u+1}) : Subsingleton (PUnit.{u+1} ⧸ I) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rfl⟩

noncomputable def zeroChart (p n : ℕ) (i0 : Fin n) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n PUnit.{u+1} where
  xs := {i0}
  xs_ne := Finset.singleton_nonempty i0
  τ := MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ => 0)
  fpair := by
    haveI := subsingleton_quotient_punit (Ideal.span {(p : PUnit.{u+1})})
    exact ⟨fun a b _ => Subsingleton.elim a b, isAdicComplete_punit _,
      fun a => ⟨fun _ => 0, Subsingleton.elim _ _, fun _ _ => funext fun _ => Subsingleton.elim _ _⟩⟩
  noeth := isNoetherianRing_punit
  α := fun i => if i = i0 then 1 else 0
  α_pos := by intro i hi; rw [Finset.mem_singleton.1 hi]; simp
  α_zero := by intro i hi; rw [if_neg (fun h => hi (Finset.mem_singleton.2 h))]
  g := 0
  complete := isAdicComplete_punit _

theorem spanIn_singleton_eq_of_inv_mem {Λ L : Type u} [CommRing Λ] [Field L] [Algebra Λ L] {R : Subalgebra Λ L} {x : L} (hx : x ∈ R)
    (hx' : x⁻¹ ∈ R) (h0 : x ≠ 0) : spanIn R {x} = (R : Set L) := by
  ext y
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx
  · intro hy
    refine ⟨⟨y * x⁻¹, R.mul_mem hy hx'⟩, ?_⟩
    rw [Subalgebra.smul_def]; simp [h0]

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [FaithfulSMul Λ K₂] [CharZero Λ] {p : ℕ} [Fact p.Prime]
  {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U)

theorem laurentMonomial_neg (T : K₂) (hT : T ≠ 0) (z : (Fin c.n → ℤ) × ℤ) (hz : IsSupportedOnLogCoords c.C.xs z) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (-z) = (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T z)⁻¹ := by
  rw [← unitMonomial_restrictExponent c T hT _ hz, ← unitMonomial_restrictExponent c T hT _ (fun i hi => by simp [hz i hi]), map_neg, unitMonomial_neg]

theorem laurentMonomial_ne_zero (T : K₂) (hT : T ≠ 0) (z : (Fin c.n → ℤ) × ℤ) (hz : IsSupportedOnLogCoords c.C.xs z) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T z ≠ 0 := by
  rw [← unitMonomial_restrictExponent c T hT _ hz]; exact unitMonomial_ne_zero _ _

theorem exists_zariskiChart_adjoinInv_of_zero_coords (T : K₂) (hT : T ≠ 0) {k : ℕ} (q : Fin 0 → (Fin c.n → ℤ) × ℤ) (w : Fin k → (Fin c.n → ℤ) × ℤ)
    (hw : ∀ m, IsSupportedOnLogCoords c.C.xs (w m)) (hk : 0 < k) (v : Fin k → ℤ)
    (hα : ((fun i => (c.C.α i : ℤ)), (0 : ℤ)) = ∑ m, v m • w m) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w))
    (d₀ : K₂) (hd₀ : d₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w) (hd₀0 : d₀ ≠ 0) (π₂ : IdealSheaf Λ K₂) (U₂ : PointSpace Λ K₂)
    (hπ : ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra.adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w) d₀), R ∈ U₂ ∧ π₂ R = spanIn R {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c}) :
    ∃ c'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π₂ U₂,
      c''.A = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra.adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w) d₀ ∧
      (∀ l, (∃ (a : Fin c.n → ℤ) (b : ℤ), (∀ i, i ∉ c.C.xs → a i = 0) ∧
          ((c''.xA l : c''.A) : K₂) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (a, b)) ∨
        (l ∉ c''.C.xs ∧ ∃ i, i ∉ c.C.xs ∧ ((c''.xA l : c''.A) : K₂) = chartCoord c i)) ∧
      ∃ w₀ ∈ c''.A, w₀ ≠ 0 ∧ w₀⁻¹ ∈ c''.A ∧
        ((∏ l, c''.xA l ^ c''.C.α l : c''.A) : K₂) * w₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c := by
  set A := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra.adjoinInv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w) d₀ with hAdef
  have hAc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hB hd₀ hd₀0).1
  have hBA : ∀ x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w, x ∈ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hwA : ∀ m, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w m) ∈ A := fun m => hBA _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨m, rfl⟩)))
  have hwA' : ∀ m, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w m))⁻¹ ∈ A := fun m => by
    rw [← laurentMonomial_neg c T hT _ (hw m)]; exact hBA _ (Algebra.subset_adjoin (Or.inr ⟨m, rfl⟩))
  have hxal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c = ∏ m, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w m) ^ v m := by
    rw [boundaryMonomial_eq_unitMonomial c T hT, show (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0 : Fin (c.C.xs.card + 1) → ℤ) =
      restrictExponent c.C.xs ((fun i => (c.C.α i : ℤ)), 0) from rfl, hα, map_sum, unitMonomial_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [map_zsmul, unitMonomial_zsmul, unitMonomial_restrictExponent c T hT _ (hw m)]
  have hxA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c ∈ A := by rw [hxal]; exact prod_mem fun m _ => zpow_mem_of_inv_mem (hwA m) (hwA' m) _
  have hxA' : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c)⁻¹ ∈ A := by
    rw [hxal, ← Finset.prod_inv_distrib]
    exact prod_mem fun m _ => by rw [← zpow_neg]; exact zpow_mem_of_inv_mem (hwA m) (hwA' m) _
  have hx0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial (K₂ := K₂) c ≠ 0 := by
    rw [hxal]; exact Finset.prod_ne_zero_iff.2 fun m _ => zpow_ne_zero _ (laurentMonomial_ne_zero c T hT _ (hw m))
  let i0 : Fin k := ⟨0, hk⟩
  let xA' : Fin k → A := fun m => ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w m), hwA m⟩
  have hprodA : (∏ i, xA' i ^ (zeroChart.{u} p k i0).α i) = xA' i0 := by
    simp [zeroChart, pow_ite, Finset.prod_ite_eq']
  have hu : IsUnit (xA' i0) :=
    IsUnit.of_mul_eq_one (⟨_, hwA' i0⟩ : A) (Subtype.ext (mul_inv_cancel₀ (laurentMonomial_ne_zero c T hT _ (hw i0))))
  have := subsingleton_quotient_punit (Ideal.span {(zeroChart.{u} p k i0).definingEquation p})
  let ι0 : A →+* PUnit.{u+1} :=
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let F0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartOfAffine (zeroChart.{u} p k i0) A (Ideal.span {∏ i, xA' i ^ (zeroChart.{u} p k i0).α i}) :=
    { ι := (Ideal.Quotient.mk _).comp ι0
      hπ := Ideal.ext fun x => by
        rw [Subsingleton.elim x 0]; exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
      modπ := fun n => ⟨fun _ => ⟨0, 0, Subsingleton.elim _ _⟩, fun r _ => by
        rw [hprodA, Ideal.span_singleton_eq_top.2 hu, Ideal.top_pow]; trivial⟩ }
  have hpi : ∀ R ∈ spec A, π₂ R = spanIn R {((∏ i, xA' i ^ (zeroChart.{u} p k i0).α i : A) : K₂)} := by
    intro R hR
    have hAR : A ≤ R := by
      obtain ⟨P, -, e⟩ := hR; rw [e]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
    rw [(hπ R hR).2, show ((∏ i, xA' i ^ (zeroChart.{u} p k i0).α i : A) : K₂) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w i0) by rw [hprodA],
      spanIn_singleton_eq_of_inv_mem (hAR hxA) (hAR hxA') hx0, spanIn_singleton_eq_of_inv_mem (hAR (hwA i0)) (hAR (hwA' i0)) (laurentMonomial_ne_zero c T hT _ (hw i0))]
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart.mk k PUnit.{u+1} (zeroChart.{u} p k i0) A hAc (fun R hR => (hπ R hR).1) xA' F0
      (fun _ => Subsingleton.elim _ _) hpi, rfl, fun l => Or.inl ⟨(w l).1, (w l).2, hw l, rfl⟩,
    ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w i0))⁻¹, A.mul_mem hxA (hwA' i0),
      mul_ne_zero hx0 (inv_ne_zero (laurentMonomial_ne_zero c T hT _ (hw i0))), ?_, ?_⟩⟩
  · rw [mul_inv, inv_inv]; exact A.mul_mem hxA' (hwA i0)
  · show ((∏ i, xA' i ^ (zeroChart.{u} p k i0).α i : A) : K₂) * _ = _
    rw [hprodA]
    show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w i0) * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.laurentMonomial c T (w i0))⁻¹) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.boundaryMonomial c
    field_simp [laurentMonomial_ne_zero c T hT _ (hw i0)]

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

set_option maxHeartbeats 1600000 in
theorem toricBaseChangeChartExists_of_zariskiChartOfFreeToroidalChart (hTZ : ZariskiChartOfFreeToroidalChart Λ p κ red s t φ) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u})
    (hER : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hRP : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfRelativelyPerfect.{u, u} p)
    (hCR : ∀ (p : ℕ) [Fact p.Prime], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.AdicCompletionIsRelativelyPerfect.{u} p)
    (hFL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) : ToricBaseChangeChartExists Λ p κ red s t φ := by
  intro hWB K K₂ _ _ _ _ _ _ _ _ π U c T hTr hadj s' k q w hRadiusTorsorChartData d₀ hd₀ hd₀0 π₂ U₂ hπ
  have : CharZero Λ := hWB.charZero
  have hpu : ¬ IsUnit (p : Λ) := by
    have hpm : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ := by
      rw [hWB.maxl]; exact Ideal.subset_span (Set.mem_insert _ _)
    exact (IsLocalRing.mem_maximalIdeal _).1 hpm
  obtain ⟨hq, hw, hbas, hunit, a, v, ha1, hα⟩ := hRadiusTorsorChartData
  have hqS : ∀ l, IsSupportedOnLogCoords c.C.xs (q l) := fun l i hi => hq l i hi
  have hwS : ∀ m, IsSupportedOnLogCoords c.C.xs (w m) := fun m i hi => hw m i hi
  have hbas' : ∀ z, IsSupportedOnLogCoords c.C.xs z → ∃! uv : (Fin s' → ℤ) × (Fin k → ℤ), z = intCombination q w uv := fun z hz => hbas z hz
  have hunit' : ∀ i ∈ c.C.xs, ((Pi.single i 1 : Fin c.n → ℤ), (0 : ℤ)) ∈ coneSubmonoid q w := fun i hi =>
    (mem_coneSubmonoid_iff q w _).2 (hunit i hi)
  have hT0 : T ≠ 0 := fun h => hTr (h ▸ isAlgebraic_zero)
  obtain ⟨T₀, hy₀⟩ := toroidalChartOfZariskiChart Λ p κ red s t φ hWB K π U c c.C.xs.card (logCoord c.C.xs) (logCoordinateUnit c) (logCoord_injective _)
    (logCoord_mem _) (fun i hi => ⟨_, logCoord_equivFin_apply _ hi⟩) (fun j => rfl)
  have hQ : ∀ z ∈ nonnegOrthant c.C.xs.card,
      Fin.append z 0 ∈ coneSubmonoid (fun l => restrictExponent c.C.xs (q l)) (fun m => restrictExponent c.C.xs (w m)) :=
    append_zero_mem_coneSubmonoid_of_mem_nonnegOrthant c.C.xs q w hunit'
  have htor := isToric_coneSubmonoid_restrictExponent c.C.xs q w hqS hwS hbas'
  have hαr : (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0 : Fin (c.C.xs.card + 1) → ℤ) =
      intCombination (fun l => restrictExponent c.C.xs (q l)) (fun m => restrictExponent c.C.xs (w m)) ((fun l => (a l : ℤ)), v) := by
    rw [show (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0 : Fin (c.C.xs.card + 1) → ℤ) =
      restrictExponent c.C.xs ((fun i => (c.C.α i : ℤ)), 0) from rfl, ← restrictExponent_intCombination]
    exact congrArg _ hα
  have hint : IsInterior (coneSubmonoid (fun l => restrictExponent c.C.xs (q l)) (fun m => restrictExponent c.C.xs (w m)))
      (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0) := by
    rw [hαr]; exact isInterior_intCombination_of_one_le _ _ a v ha1
  have hind : AlgebraicIndependent K (fun i => (unitOfNeZero T hT0 i : K₂)) :=
    algebraicIndependent_unique_type_iff.2 hTr
  have hadj' : IntermediateField.adjoin K (Set.range fun i => (unitOfNeZero T hT0 i : K₂)) = ⊤ := by
    have e1 : (Set.range fun i => (unitOfNeZero T hT0 i : K₂)) = {T} := by
      ext x; simp [unitOfNeZero, eq_comm]
    rw [e1]; exact hadj
  have hChart := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChange Λ hL hER hRP hCR hFL p κ red e m s t φ hWB K c.A
    (nonnegOrthant c.C.xs.card) (logCoordinateUnit c) _ hpu c.chart T₀ 1 K₂ (unitOfNeZero T hT0) hind hadj' _ htor hQ hint _ rfl _ rfl).1
  have hApe := adjoinMonomials_coneSubmonoid_eq_monomialAlgebra c q w T hT0 hqS hwS
  by_cases hs0 : s' = 0
  · subst hs0
    have hk : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      obtain ⟨uv, huv, -⟩ := hbas' ((0 : Fin c.n → ℤ), (1 : ℤ)) (fun i _ => rfl)
      have := congrArg Prod.snd huv
      simp [intCombination] at this
    have hα' : ((fun i => (c.C.α i : ℤ)), (0 : ℤ)) = ∑ m, v m • w m := by
      rw [hα]; simp
    exact exists_zariskiChart_adjoinInv_of_zero_coords c T hT0 q w hwS hk v hα' (hApe ▸ hChart) d₀ hd₀ hd₀0 π₂ U₂ hπ
  let T₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange.adjoinToricChart T₀ hQ htor hint (unitOfNeZero T hT0) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricFPairFlatOverMonoidAlgebra hL)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian (hRP p) (hCR p) hFL hind hWB.noeth c.chart.1
  have hπ' : ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (adjoinMonomials c.A (coneSubmonoid (fun l => restrictExponent c.C.xs (q l)) (fun m => restrictExponent c.C.xs (w m)))
      (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT0))) d₀), R ∈ U₂ ∧
      π₂ R = spanIn R {unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT0)) (Fin.append (fun j => (c.C.α (logCoord c.C.xs j) : ℤ)) 0)} := by
    rw [hApe, ← boundaryMonomial_eq_unitMonomial c T hT0]; exact hπ
  obtain ⟨c'', hA'', hcoord, hprod⟩ := hTZ hWB K₂ _ (c.C.xs.card + 1) _ _ _ T₁ s' k (fun l => restrictExponent c.C.xs (q l))
    (fun m => restrictExponent c.C.xs (w m)) a v hChart (existsUnique_intCombination_restrictExponent c.C.xs q w hqS hwS hbas') (fun z => mem_coneSubmonoid_iff _ _ z) hαr ha1
    (Nat.pos_of_ne_zero hs0) d₀ (by rw [hApe]; exact hd₀) hd₀0 π₂ U₂ hπ'
  refine ⟨c'', by rw [hA'', hApe]; rfl, fun l => ?_, ?_⟩
  · rcases hcoord l with ⟨l', hl'⟩ | ⟨m, hm⟩ | ⟨hl, j, hj⟩
    · exact Or.inl ⟨(q l').1, (q l').2, hq l', by rw [hl', unitMonomial_restrictExponent c T hT0 _ (hqS l')]⟩
    · exact Or.inl ⟨(w m).1, (w m).2, hw m, by rw [hm, unitMonomial_restrictExponent c T hT0 _ (hwS m)]⟩
    · obtain ⟨i, hi, hyi⟩ := hy₀ j
      refine Or.inr ⟨hl, i, hi, ?_⟩
      rw [hj]
      show algebraMap K K₂ (T₀.y j) = _
      rw [hyi]; rfl
  · refine ⟨unitMonomial (appendUnits (logCoordinateUnit c) (unitOfNeZero T hT0)) (∑ m, v m • restrictExponent c.C.xs (w m)), ?_, unitMonomial_ne_zero _ _, ?_, ?_⟩
    · rw [hA'']
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ (Algebra.subset_adjoin (Or.inr ⟨_, (mem_coneSubmonoid_iff _ _ _).2 ⟨0, v, by simp⟩, rfl⟩))
    · rw [hA'', ← unitMonomial_neg]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ (Algebra.subset_adjoin (Or.inr ⟨_, (mem_coneSubmonoid_iff _ _ _).2
        ⟨0, -v, by simp [Finset.sum_neg_distrib]⟩, rfl⟩))
    · rw [hprod, ← boundaryMonomial_eq_unitMonomial c T hT0]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ToricBaseChange
