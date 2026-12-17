import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightedGaussNormMul
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field L] [Algebra k L]

def toFieldRange (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) : S →+* i.fieldRange where
  toFun x := ⟨x, hS x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aeval_map_toFieldRange (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (p : MvPolynomial ι S) : MvPolynomial.aeval v (p.map (toFieldRange i S hS)) = MvPolynomial.aeval v p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem algebraicIndependent_of_le_fieldRange (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) : AlgebraicIndependent S v := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have h2 : p.map (toFieldRange i S hS) = 0 := (injective_iff_map_eq_zero _).1
    (algebraicIndependent_iff_injective_aeval.1 hv) _ (by rw [aeval_map_toFieldRange]; exact hp)
  ext d
  have := congrArg (fun q => ((MvPolynomial.coeff d q : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_map, toFieldRange] using this

theorem mem_fieldRange_of_mem_map (i : K →ₐ[k] L) (W : Subalgebra vk.integer K) : ∀ x ∈ W.map (i.restrictScalars vk.integer), x ∈ i.fieldRange := by
  rintro _ ⟨b, -, rfl⟩
  exact ⟨b, rfl⟩

theorem toFun_zero (w : SeminormPoint vk K) : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

variable (i : K →ₐ[k] L) (w : SeminormPoint vk K) {ι : Type} [Fintype ι] (v : ι → L) (r : ι → ℝ)

noncomputable def coeffSeminorm (x : w.R.map (i.restrictScalars vk.integer)) : ℝ := w.v (Function.invFun i (x : L))

theorem coeffSeminorm_eq_toFun (x : w.R.map (i.restrictScalars vk.integer)) {f : K} (hf : (x : L) = i f) : coeffSeminorm i w x = w.v f := by
  unfold coeffSeminorm
  rw [hf, Function.leftInverse_invFun (f := (i : K → L)) i.toRingHom.injective f]

theorem isMulUltrametricSeminorm_coeffSeminorm : IsMulUltrametricSeminorm (coeffSeminorm i w) := by
  have rep : ∀ x : w.R.map (i.restrictScalars vk.integer), ∃ f ∈ w.R, (x : L) = i f := fun x => by
    obtain ⟨f, hf, e⟩ := Subalgebra.mem_map.1 x.2
    exact ⟨f, hf, e.symm⟩
  refine ⟨fun x => w.nonneg _, ?_, ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [coeffSeminorm_eq_toFun i w 0 (f := 0) (by simp), toFun_zero]
  · rw [coeffSeminorm_eq_toFun i w 1 (f := 1) (by simp), w.one]
  · obtain ⟨f, hf, hx⟩ := rep x
    obtain ⟨g, hg, hy⟩ := rep y
    rw [coeffSeminorm_eq_toFun i w x hx, coeffSeminorm_eq_toFun i w y hy, coeffSeminorm_eq_toFun i w (x * y) (f := f * g) (by push_cast; rw [hx, hy, map_mul]),
      w.mul f hf g hg]
  · obtain ⟨f, hf, hx⟩ := rep x
    obtain ⟨g, hg, hy⟩ := rep y
    rw [coeffSeminorm_eq_toFun i w x hx, coeffSeminorm_eq_toFun i w y hy, coeffSeminorm_eq_toFun i w (x + y) (f := f + g) (by push_cast; rw [hx, hy, map_add])]
    exact w.add f hf g hg

def IsInLaurentRing (x : L) : Prop :=
  ∃ M : ℕ, ∃ p : MvPolynomial ι (w.R.map (i.restrictScalars vk.integer)), x * (∏ a, v a) ^ M = MvPolynomial.aeval v p

open Classical in
noncomputable def gaussSeminorm (x : L) : ℝ :=
  if h : IsInLaurentRing i w v x then weightedGaussNorm (coeffSeminorm i w) r (Classical.choose (Classical.choose_spec h)) / (∏ a, r a) ^ (Classical.choose h)
  else 0

theorem aeval_prod_X : MvPolynomial.aeval v (∏ a, MvPolynomial.X a : MvPolynomial ι (w.R.map (i.restrictScalars vk.integer))) = ∏ a, v a := by
  rw [map_prod]; simp

variable {i w v r}

theorem weightedGaussNorm_coeffSeminorm_prod_X (hr : ∀ a, 0 < r a) : weightedGaussNorm (coeffSeminorm i w) r (∏ a, MvPolynomial.X a : MvPolynomial ι (w.R.map (i.restrictScalars vk.integer))) = ∏ a, r a := by
  rw [weightedGaussNorm_prod (isMulUltrametricSeminorm_coeffSeminorm i w) hr]
  exact Finset.prod_congr rfl fun a _ => weightedGaussNorm_X (isMulUltrametricSeminorm_coeffSeminorm i w) hr a

theorem gaussSeminorm_eq_of_mul_prod_pow_eq_aeval (hv : AlgebraicIndependent i.fieldRange v) (hr : ∀ a, 0 < r a) {x : L} {M : ℕ}
    {p : MvPolynomial ι (w.R.map (i.restrictScalars vk.integer))} (h : x * (∏ a, v a) ^ M = MvPolynomial.aeval v p) :
    gaussSeminorm i w v r x = weightedGaussNorm (coeffSeminorm i w) r p / (∏ a, r a) ^ M := by
  have hL : IsInLaurentRing i w v x := ⟨M, p, h⟩
  have inj := algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_of_le_fieldRange i _ (mem_fieldRange_of_mem_map i w.R) v hv)
  unfold gaussSeminorm
  rw [dif_pos hL]
  have h0 := Classical.choose_spec (Classical.choose_spec hL)
  set M0 := Classical.choose hL
  set p0 := Classical.choose (Classical.choose_spec hL)
  have hρ : 0 < ∏ a, r a := Finset.prod_pos fun a _ => hr a
  have hA := isMulUltrametricSeminorm_coeffSeminorm i w
  have e : p0 * (∏ a, MvPolynomial.X a) ^ M = p * (∏ a, MvPolynomial.X a) ^ M0 := by
    apply inj
    rw [map_mul, map_mul, map_pow, map_pow, aeval_prod_X, ← h0, ← h]; ring
  have e2 := congrArg (weightedGaussNorm (coeffSeminorm i w) r) e
  rw [weightedGaussNorm_mul hA hr, weightedGaussNorm_mul hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_coeffSeminorm_prod_X hr] at e2
  rw [div_eq_div_iff (pow_pos hρ _).ne' (pow_pos hρ _).ne']
  exact e2

theorem isInLaurentRing_mul {x y : L} (hx : IsInLaurentRing i w v x) (hy : IsInLaurentRing i w v y) : IsInLaurentRing i w v (x * y) := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  exact ⟨M + N, p * q, by rw [map_mul, ← hp, ← hq]; ring⟩

theorem isInLaurentRing_add {x y : L} (hx : IsInLaurentRing i w v x) (hy : IsInLaurentRing i w v y) : IsInLaurentRing i w v (x + y) := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  exact ⟨M + N, p * (∏ a, MvPolynomial.X a) ^ N + q * (∏ a, MvPolynomial.X a) ^ M, by
    rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_prod_X, ← hp, ← hq]; ring⟩

theorem isInLaurentRing_map_of_mem {f : K} (hf : f ∈ w.R) : IsInLaurentRing i w v (i f) :=
  ⟨0, MvPolynomial.C ⟨i f, (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)⟩, by simp⟩

theorem isInLaurentRing_generator (a : ι) : IsInLaurentRing i w v (v a) := ⟨0, MvPolynomial.X a, by simp⟩

theorem isInLaurentRing_generator_inv (hv0 : ∀ a, v a ≠ 0) (a : ι) : IsInLaurentRing i w v (v a)⁻¹ := by
  classical
  refine ⟨1, ∏ b ∈ Finset.univ.erase a, MvPolynomial.X b, ?_⟩
  rw [map_prod, pow_one, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), ← mul_assoc,
    inv_mul_cancel₀ (hv0 a), one_mul]
  simp

def laurentSubalgebra : Subalgebra vk.integer L where
  carrier := {x | IsInLaurentRing i w v x}
  mul_mem' := isInLaurentRing_mul
  add_mem' := isInLaurentRing_add
  algebraMap_mem' c := by
    show IsInLaurentRing i w v (algebraMap k L c)
    rw [← i.commutes c]
    exact isInLaurentRing_map_of_mem (Subalgebra.algebraMap_mem _ c)

section
variable (hv : AlgebraicIndependent i.fieldRange v) (hr : ∀ a, 0 < r a)
include hv hr

theorem gaussSeminorm_aeval (p : MvPolynomial ι (w.R.map (i.restrictScalars vk.integer))) : gaussSeminorm i w v r (MvPolynomial.aeval v p) = weightedGaussNorm (coeffSeminorm i w) r p := by
  rw [gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr (M := 0) (p := p) (by simp)]; simp

theorem gaussSeminorm_mul {x y : L} (hx : IsInLaurentRing i w v x) (hy : IsInLaurentRing i w v y) : gaussSeminorm i w v r (x * y) = gaussSeminorm i w v r x * gaussSeminorm i w v r y := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  rw [gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr hp, gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr hq, gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr (M := M + N) (p := p * q) (by rw [map_mul, ← hp, ← hq]; ring),
    weightedGaussNorm_mul (isMulUltrametricSeminorm_coeffSeminorm i w) hr, pow_add, mul_div_mul_comm]

theorem gaussSeminorm_add_le {x y : L} (hx : IsInLaurentRing i w v x) (hy : IsInLaurentRing i w v y) : gaussSeminorm i w v r (x + y) ≤ max (gaussSeminorm i w v r x) (gaussSeminorm i w v r y) := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  have hA := isMulUltrametricSeminorm_coeffSeminorm i w
  have hρ : 0 < ∏ a, r a := Finset.prod_pos fun a _ => hr a
  rw [gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr hp, gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr hq, gaussSeminorm_eq_of_mul_prod_pow_eq_aeval hv hr (M := M + N)
    (p := p * (∏ a, MvPolynomial.X a) ^ N + q * (∏ a, MvPolynomial.X a) ^ M)
    (by rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_prod_X, ← hp, ← hq]; ring)]
  rw [div_le_iff₀ (pow_pos hρ _)]
  calc _ ≤ max (weightedGaussNorm (coeffSeminorm i w) r (p * (∏ a, MvPolynomial.X a) ^ N)) (weightedGaussNorm (coeffSeminorm i w) r (q * (∏ a, MvPolynomial.X a) ^ M)) :=
        weightedGaussNorm_add_le hA hr _ _
    _ = _ := by
      rw [weightedGaussNorm_mul hA hr, weightedGaussNorm_mul hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_coeffSeminorm_prod_X hr, max_mul_of_nonneg _ _ (pow_pos hρ _).le]
      have h1 : (∏ a, r a) ^ M ≠ 0 := (pow_pos hρ _).ne'
      have h2 : (∏ a, r a) ^ N ≠ 0 := (pow_pos hρ _).ne'
      rw [pow_add]
      congr 1
      · field_simp
      · rw [mul_comm ((∏ a, r a) ^ M)]; field_simp

theorem gaussSeminorm_nonneg (x : L) : 0 ≤ gaussSeminorm i w v r x := by
  have hρ : 0 < ∏ a, r a := Finset.prod_pos fun a _ => hr a
  unfold gaussSeminorm
  split_ifs
  · exact div_nonneg (weightedGaussNorm_nonneg (isMulUltrametricSeminorm_coeffSeminorm i w) hr _) (pow_pos hρ _).le
  · exact le_refl _

theorem gaussSeminorm_coe (c : w.R.map (i.restrictScalars vk.integer)) : gaussSeminorm i w v r c = coeffSeminorm i w c := by
  have := gaussSeminorm_aeval hv hr (MvPolynomial.C c)
  rwa [MvPolynomial.aeval_C, weightedGaussNorm_C (isMulUltrametricSeminorm_coeffSeminorm i w) hr] at this

theorem gaussSeminorm_map_of_mem {f : K} (hf : f ∈ w.R) : gaussSeminorm i w v r (i f) = w.v f :=
  (gaussSeminorm_coe hv hr ⟨i f, Subalgebra.mem_map.2 ⟨f, hf, rfl⟩⟩).trans (coeffSeminorm_eq_toFun i w _ rfl)

theorem gaussSeminorm_zero : gaussSeminorm i w v r 0 = 0 := by
  have := gaussSeminorm_map_of_mem hv hr (w := w) (zero_mem _)
  rwa [map_zero, toFun_zero] at this

theorem gaussSeminorm_one : gaussSeminorm i w v r 1 = 1 := by
  have := gaussSeminorm_map_of_mem hv hr (w := w) (one_mem _)
  rwa [map_one, w.one] at this

theorem gaussSeminorm_generator (a : ι) : gaussSeminorm i w v r (v a) = r a := by
  have := gaussSeminorm_aeval hv hr (w := w) (MvPolynomial.X a)
  rwa [MvPolynomial.aeval_X, weightedGaussNorm_X (isMulUltrametricSeminorm_coeffSeminorm i w) hr] at this
end
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
