import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.RestrictedSystems
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.FullValueGroupHull
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
import Desingularization.CompleteValuedFields.NormedFieldRingHomNorm
import Desingularization.LogResolution.UniformizationStates.SeparableDiagonalLocus
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.ClosureAlgebraicClosure
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
open scoped TensorProduct NNReal
open Filter Topology Polynomial IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.SphericalCompleteness Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {L₁ L₂ L₃ : Type u} [Field L₁] [Field L₂] [Field L₃] {w₁ : Valuation L₁ ℝ≥0}
  {w₂ : Valuation L₂ ℝ≥0} {w₃ : Valuation L₃ ℝ≥0}

def boundedSeqMap (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences w₁ →+* Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences w₂ where
  toFun g := ⟨fun k => f ((g : ℕ → L₁) k), by
    obtain ⟨R, hR⟩ := g.2
    exact ⟨R, fun k => by rw [hf]; exact hR k⟩⟩
  map_one' := Subtype.ext (funext fun k => by simp)
  map_mul' a b := Subtype.ext (funext fun k => by simp)
  map_zero' := Subtype.ext (funext fun k => by simp)
  map_add' a b := Subtype.ext (funext fun k => by simp)

lemma boundedSeqMap_apply (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (g : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences w₁) (k : ℕ) :
    ((boundedSeqMap f hf g : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences w₂) : ℕ → L₂) k = f ((g : ℕ → L₁) k) := rfl

lemma ultralimNorm_boundedSeqMap (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (g : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences w₁) :
    Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultralimNorm w₂ (boundedSeqMap f hf g) = Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultralimNorm w₁ g := by
  refine Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultralimNorm_eq_of_tendsto w₂ ?_
  show Tendsto (fun k => (w₂ (f ((g : ℕ → L₁) k)) : ℝ)) Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.hyperfilterNat (𝓝 (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultralimNorm w₁ g))
  simp only [hf]
  exact Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.tendsto_ultralimNorm w₁ g

noncomputable def ultrapowerMap (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w₁ →+* Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w₂ :=
  (Ideal.Quotient.lift (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.nullIdeal w₁) ((Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClassHom w₂).comp (boundedSeqMap f hf)) (fun g hg => by
    show Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass w₂ (boundedSeqMap f hf g) = 0
    rw [← norm_eq_zero, Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.norm_ultrapowerClass, ultralimNorm_boundedSeqMap, ← Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.mem_nullIdeal_iff_ultralimNorm_eq_zero]
    exact hg)).comp (WithAbs.equiv (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerAbs w₁)).toRingHom

lemma ultrapowerMap_ultrapowerClass (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (g : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences w₁) :
    ultrapowerMap f hf (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass w₁ g) = Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass w₂ (boundedSeqMap f hf g) := rfl

lemma norm_ultrapowerMap (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (x : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w₁) :
    ‖ultrapowerMap f hf x‖ = ‖x‖ := by
  obtain ⟨g, rfl⟩ := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass_surjective w₁ x
  rw [ultrapowerMap_ultrapowerClass, Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.norm_ultrapowerClass, Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.norm_ultrapowerClass, ultralimNorm_boundedSeqMap]

lemma ultrapowerMap_diagonalEmbedding (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (a : L₁) :
    ultrapowerMap f hf (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.diagonalEmbedding w₁ a) = Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.diagonalEmbedding w₂ (f a) := rfl

lemma ultrapowerMap_comp (f : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (g : L₂ →+* L₃)
    (hg : ∀ a, w₃ (g a) = w₂ a) (x : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w₁) :
    ultrapowerMap g hg (ultrapowerMap f hf x) = ultrapowerMap (g.comp f) (fun a => (hg _).trans (hf a)) x := by
  obtain ⟨h, rfl⟩ := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass_surjective w₁ x
  rfl

lemma ultrapowerMap_congr (f f' : L₁ →+* L₂) (hf : ∀ a, w₂ (f a) = w₁ a) (hf' : ∀ a, w₂ (f' a) = w₁ a)
    (h : ∀ a, f a = f' a) (x : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w₁) : ultrapowerMap f hf x = ultrapowerMap f' hf' x := by
  obtain ⟨g, rfl⟩ := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass_surjective w₁ x
  rw [ultrapowerMap_ultrapowerClass, ultrapowerMap_ultrapowerClass]
  congr 1
  exact Subtype.ext (funext fun k => h _)

end

theorem completeSpace_normedUltrapower {L : Type u} [Field L] (w : Valuation L ℝ≥0) : CompleteSpace (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower w) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  obtain ⟨x, hx⟩ := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.nestedClosedBallsIntersect_normedUltrapower w u (fun n => (1 / 2 : ℝ) ^ n)
    (fun a b hab => pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) (fun n => by
      have := hu n (n + 1) n (by omega) le_rfl
      rw [dist_eq_norm] at this
      exact this.le)
  refine ⟨x, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact hx n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.SphericalCompleteness Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

theorem exists_seq_norm_tendsto {K : Type u} [NormedField K] [IsAlgClosed K] (c : K) (hc : 1 < ‖c‖)
    (r : ℝ) (hr : 0 < r) :
    ∃ a : ℕ → K, (∀ n, ‖a n‖ ≤ r * ‖c‖) ∧ Tendsto (fun n => ‖a n‖) atTop (𝓝 r) := by
  set t := ‖c‖ with ht
  have ht0 : 0 < t := by linarith
  set s := Real.logb t r
  have hts : t ^ s = r := Real.rpow_logb ht0 hc.ne' hr
  have key : ∀ n : ℕ, ∃ x : K, x ^ (n + 1) = c ^ (⌈((n : ℝ) + 1) * s⌉) := fun n =>
    IsAlgClosed.exists_pow_nat_eq _ (Nat.succ_pos n)
  choose a ha using key
  have hnorm : ∀ n, ‖a n‖ = t ^ ((⌈((n : ℝ) + 1) * s⌉ : ℝ) / ((n : ℝ) + 1)) := by
    intro n
    have h1 : ‖a n‖ ^ (n + 1) = t ^ ((⌈((n : ℝ) + 1) * s⌉ : ℤ) : ℝ) := by
      rw [← norm_pow, ha, norm_zpow, Real.rpow_intCast]
    have h2 := Real.pow_rpow_inv_natCast (norm_nonneg (a n)) (Nat.succ_ne_zero n)
    rw [← h2, h1, ← Real.rpow_mul ht0.le]
    congr 1
    push_cast
    ring
  have hlow : ∀ n, r ≤ ‖a n‖ := by
    intro n
    rw [hnorm, ← hts]
    apply Real.rpow_le_rpow_of_exponent_le hc.le
    rw [le_div_iff₀ (by positivity)]
    have := Int.le_ceil (((n : ℝ) + 1) * s)
    linarith
  have hup : ∀ n, ‖a n‖ ≤ r * t ^ (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [hnorm, ← hts, ← Real.rpow_add ht0]
    apply Real.rpow_le_rpow_of_exponent_le hc.le
    rw [div_le_iff₀ (by positivity)]
    have he : (s + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * s + 1 := by
      field_simp
    have := Int.ceil_lt_add_one (((n : ℝ) + 1) * s)
    rw [he]
    linarith
  refine ⟨a, fun n => (hup n).trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hr.le
    conv_rhs => rw [← Real.rpow_one t]
    apply Real.rpow_le_rpow_of_exponent_le hc.le
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · have h1 : Tendsto (fun n : ℕ => t ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have := ((Real.continuousAt_const_rpow ht0.ne').tendsto).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun n : ℕ => r * t ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 r) := by
      simpa using h1.const_mul r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hlow hup

theorem exists_normedUltrapower_norm_eq {K : Type u} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    (hnt : ∃ c : K, 1 < ‖c‖) (r : ℝ) (hr : 0 ≤ r) : ∃ c : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower (normValuation K), ‖c‖ = r := by
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨0, norm_zero⟩
  obtain ⟨c, hc⟩ := hnt
  obtain ⟨a, hab, hT⟩ := exists_seq_norm_tendsto c hc r hr
  let g : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.boundedSequences (normValuation K) := ⟨a, ⟨r * ‖c‖, fun k => hab k⟩⟩
  refine ⟨Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultrapowerClass _ g, ?_⟩
  rw [Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.norm_ultrapowerClass]
  refine Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.ultralimNorm_eq_of_tendsto _ ?_
  have hle : Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.hyperfilterNat ≤ (atTop : Filter ℕ) := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  exact hT.mono_left hle

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.SphericalCompleteness Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

lemma normValuation_map_eq_of_isometry {L₁ L₂ : Type u} [NormedField L₁] [IsUltrametricDist L₁] [NormedField L₂]
    [IsUltrametricDist L₂] (f : L₁ →+* L₂) (hf : ∀ a, ‖f a‖ = ‖a‖) (a : L₁) :
    normValuation L₂ (f a) = normValuation L₁ a := NNReal.eq (hf a)

lemma algebraMap_tmul_one_eq_one_tmul_algebraMap {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] (c : R) :
    (algebraMap R A c) ⊗ₜ[R] (1 : B) = (1 : A) ⊗ₜ[R] (algebraMap R B c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

def NonstandardHull (L : Type u) [NormedField L] [IsUltrametricDist L] : Type u := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower (normValuation L)

section
variable (L : Type u) [NormedField L] [IsUltrametricDist L]
noncomputable instance instNormedFieldHu : NormedField (NonstandardHull L) :=
  inferInstanceAs (NormedField (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower (normValuation L)))
instance instIsUltrametricDistHu : IsUltrametricDist (NonstandardHull L) :=
  inferInstanceAs (IsUltrametricDist (Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.NormedUltrapower (normValuation L)))
instance instCompleteSpaceHu : CompleteSpace (NonstandardHull L) := completeSpace_normedUltrapower (normValuation L)
instance instIsAlgClosedHu [IsAlgClosed L] : IsAlgClosed (NonstandardHull L) := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.isAlgClosed_normedUltrapower (normValuation L)
end

variable {L L₁ L₂ L₃ : Type u} [NormedField L] [IsUltrametricDist L] [NormedField L₁]
  [IsUltrametricDist L₁] [NormedField L₂] [IsUltrametricDist L₂] [NormedField L₃] [IsUltrametricDist L₃]

noncomputable def diagonalEmbedding (L : Type u) [NormedField L] [IsUltrametricDist L] : L →+* NonstandardHull L :=
  Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.diagonalEmbedding (normValuation L)

lemma norm_diagonalEmbedding (a : L) : ‖diagonalEmbedding L a‖ = ‖a‖ := Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension.norm_diagonalEmbedding _ a

noncomputable def hullMap (f : L₁ →+* L₂) (hf : ∀ a, ‖f a‖ = ‖a‖) : NonstandardHull L₁ →+* NonstandardHull L₂ :=
  ultrapowerMap f (normValuation_map_eq_of_isometry f hf)

lemma norm_hullMap (f : L₁ →+* L₂) (hf : ∀ a, ‖f a‖ = ‖a‖) (x : NonstandardHull L₁) : ‖hullMap f hf x‖ = ‖x‖ :=
  norm_ultrapowerMap f (normValuation_map_eq_of_isometry f hf) x

lemma hullMap_diagonalEmbedding (f : L₁ →+* L₂) (hf : ∀ a, ‖f a‖ = ‖a‖) (a : L₁) : hullMap f hf (diagonalEmbedding L₁ a) = diagonalEmbedding L₂ (f a) :=
  rfl

lemma hullMap_comp (f : L₁ →+* L₂) (hf : ∀ a, ‖f a‖ = ‖a‖) (g : L₂ →+* L₃) (hg : ∀ a, ‖g a‖ = ‖a‖)
    (x : NonstandardHull L₁) : hullMap g hg (hullMap f hf x) = hullMap (g.comp f) (fun a => (hg _).trans (hf a)) x :=
  ultrapowerMap_comp f (normValuation_map_eq_of_isometry f hf) g (normValuation_map_eq_of_isometry g hg) x

lemma hullMap_congr (f f' : L₁ →+* L₂) (hf : ∀ a, ‖f a‖ = ‖a‖) (hf' : ∀ a, ‖f' a‖ = ‖a‖)
    (h : ∀ a, f a = f' a) (x : NonstandardHull L₁) : hullMap f hf x = hullMap f' hf' x :=
  ultrapowerMap_congr f f' (normValuation_map_eq_of_isometry f hf) (normValuation_map_eq_of_isometry f' hf') h x

lemma charP_nonstandardHull (p : ℕ) [CharP L p] : CharP (NonstandardHull L) p :=
  charP_of_injective_ringHom (diagonalEmbedding L).injective p

noncomputable def hullNormedAlgebra (K M : Type u) [NormedField K] [IsUltrametricDist K] [NormedField M]
    [IsUltrametricDist M] [NormedAlgebra K M] : NormedAlgebra (NonstandardHull K) (NonstandardHull M) :=
  { (hullMap (algebraMap K M) (fun a => norm_algebraMap' M a)).toAlgebra with
    norm_smul_le := fun c x => by
      show ‖hullMap (algebraMap K M) (fun a => norm_algebraMap' M a) c * x‖ ≤ ‖c‖ * ‖x‖
      rw [norm_mul, norm_hullMap] }

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {K M K' M' : Type u} [Field K] [Field M] [Algebra K M] [Field K'] [Field M'] [Algebra K' M']

theorem exists_tensorProduct_map_tmul (e : M →+* M') (dK : K →+* K')
    (hc : ∀ c, e (algebraMap K M c) = algebraMap K' M' (dK c)) :
    ∃ φ : M ⊗[K] M →+* M' ⊗[K'] M', ∀ a b, φ (a ⊗ₜ b) = e a ⊗ₜ e b := by
  letI : Algebra K (M' ⊗[K'] M') := ((algebraMap K' (M' ⊗[K'] M')).comp dK).toAlgebra
  let fL : M →ₐ[K] M' ⊗[K'] M' :=
    { (Algebra.TensorProduct.includeLeftRingHom).comp e with
      commutes' := fun c => by
        show (e (algebraMap K M c)) ⊗ₜ[K'] (1 : M') = algebraMap K' (M' ⊗[K'] M') (dK c)
        rw [hc, Algebra.TensorProduct.algebraMap_apply] }
  let fR : M →ₐ[K] M' ⊗[K'] M' :=
    { (Algebra.TensorProduct.includeRight (R := K') (A := M') (B := M')).toRingHom.comp e with
      commutes' := fun c => by
        show (1 : M') ⊗ₜ[K'] (e (algebraMap K M c)) = algebraMap K' (M' ⊗[K'] M') (dK c)
        rw [hc, Algebra.TensorProduct.algebraMap_apply, algebraMap_tmul_one_eq_one_tmul_algebraMap] }
  refine ⟨(Algebra.TensorProduct.lift fL fR (fun _ _ => Commute.all _ _)).toRingHom, fun a b => ?_⟩
  show fL a * fR b = _
  show (e a ⊗ₜ[K'] (1 : M')) * ((1 : M') ⊗ₜ[K'] e b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem exists_tensorProduct_lift_tmul_eq_mul {Ω : Type u} [Field Ω] (H₁ H₂ : M' →+* Ω)
    (h : ∀ d, H₁ (algebraMap K' M' d) = H₂ (algebraMap K' M' d)) :
    ∃ Ψ : M' ⊗[K'] M' →+* Ω, ∀ a b, Ψ (a ⊗ₜ b) = H₁ a * H₂ b := by
  letI : Algebra K' Ω := (H₁.comp (algebraMap K' M')).toAlgebra
  let gL : M' →ₐ[K'] Ω := { H₁ with commutes' := fun d => rfl }
  let gR : M' →ₐ[K'] Ω := { H₂ with commutes' := fun d => (h d).symm }
  exact ⟨(Algebra.TensorProduct.lift gL gR (fun _ _ => Commute.all _ _)).toRingHom, fun a b => rfl⟩

end

section
variable {K M K' M' : Type u} [NormedField K] [NormedField M] [NormedAlgebra K M]
  [NormedField K'] [NormedField M'] [NormedAlgebra K' M']

theorem exists_mem_tensorSpectrum_comp_eq {R Ω : Type u} [Field R] [NormedField Ω] [IsUltrametricDist Ω]
    (e : M →+* M') (φ : M ⊗[K] M →+* M' ⊗[K'] M') (hφ : ∀ a b, φ (a ⊗ₜ b) = e a ⊗ₜ e b)
    (y : M ⊗[K] M → ℝ) (ψ : M ⊗[K] M →+* R) (d : R →+* Ω) (hψ : ∀ z, ‖d (ψ z)‖ = y z)
    (H₁ H₂ : M' →+* Ω) (hH₁ : ∀ a, ‖H₁ a‖ = ‖a‖) (hH₂ : ∀ a, ‖H₂ a‖ = ‖a‖)
    (hK : ∀ c, H₁ (algebraMap K' M' c) = H₂ (algebraMap K' M' c))
    (h₁ : ∀ a, H₁ (e a) = d (ψ (a ⊗ₜ 1))) (h₂ : ∀ a, H₂ (e a) = d (ψ (1 ⊗ₜ a))) :
    ∃ y' ∈ tensorSpectrum K' M' M', (fun z => y' (φ z)) = y := by
  obtain ⟨Ψ, hΨ⟩ := exists_tensorProduct_lift_tmul_eq_mul H₁ H₂ hK
  refine ⟨fun z => ‖Ψ z‖, ⟨fun a b => by simp, fun a b => by
      simpa using IsUltrametricDist.norm_add_le_max (Ψ a) (Ψ b), fun a b => by
      show ‖Ψ (a ⊗ₜ b)‖ = _
      rw [hΨ, norm_mul, hH₁, hH₂]⟩, ?_⟩
  funext z
  have key : Ψ (φ z) = d (ψ z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hφ, hΨ, h₁, h₂, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    | add x z hx hz => rw [map_add, map_add, hx, hz, map_add, map_add]
  show ‖Ψ (φ z)‖ = y z
  rw [key, hψ]

end

set_option synthInstance.maxHeartbeats 100000 in
theorem existsFullValueGroupHull (p : ℕ) : Desingularization.LogResolution.PBasisDegree.FullValueGroupHull.ExistsFullValueGroupHull.{u} p := by
  intro K M _ _ _ _ _ _ _ _ _ hnt
  letI : NormedAlgebra (NonstandardHull K) (NonstandardHull M) := hullNormedAlgebra K M
  haveI : CharP (NonstandardHull K) p := charP_nonstandardHull p
  have hcomm : ∀ c : K, diagonalEmbedding M (algebraMap K M c) = algebraMap (NonstandardHull K) (NonstandardHull M) (diagonalEmbedding K c) := fun c => rfl
  obtain ⟨φ, hφ⟩ := exists_tensorProduct_map_tmul (diagonalEmbedding M) (diagonalEmbedding K) hcomm
  refine ⟨NonstandardHull K, NonstandardHull M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, diagonalEmbedding M, φ,
    exists_normedUltrapower_norm_eq hnt, norm_diagonalEmbedding, hφ, ?_⟩
  intro y hy
  have hy1 : y 1 = 1 := by
    have := hy.2.2 1 1
    rw [← Algebra.TensorProduct.one_def] at this
    simpa using this
  obtain ⟨R, _, _, ψ, hψ⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_normedField_norm_comp_eq y hy.1 hy.2.1 hy1 (TensorSpectrumClopen.apply_zero_of_mem_tensorSpectrum hy)
    (TensorSpectrumClopen.apply_nonneg_of_mem_tensorSpectrum hy)
  let ι₁ : M →+* R := ψ.comp Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : M →+* R := ψ.comp (Algebra.TensorProduct.includeRight (R := K) (A := M) (B := M)).toRingHom
  have hι₁ : ∀ a, ‖ι₁ a‖ = ‖a‖ := fun a => by
    show ‖ψ (a ⊗ₜ 1)‖ = _
    rw [hψ, hy.2.2]; simp
  have hι₂ : ∀ a, ‖ι₂ a‖ = ‖a‖ := fun a => by
    show ‖ψ (1 ⊗ₜ a)‖ = _
    rw [hψ, hy.2.2]; simp
  have hι : ∀ c : K, ι₁ (algebraMap K M c) = ι₂ (algebraMap K M c) := fun c => by
    show ψ (algebraMap K M c ⊗ₜ 1) = ψ (1 ⊗ₜ algebraMap K M c)
    rw [algebraMap_tmul_one_eq_one_tmul_algebraMap]
  have hα : ∀ a : K, ‖algebraMap K M a‖ = ‖a‖ := fun a => norm_algebraMap' M a
  refine exists_mem_tensorSpectrum_comp_eq (diagonalEmbedding M) φ hφ y ψ (diagonalEmbedding R) (fun z => by rw [norm_diagonalEmbedding, hψ]) (hullMap ι₁ hι₁) (hullMap ι₂ hι₂)
    (norm_hullMap ι₁ hι₁) (norm_hullMap ι₂ hι₂) (fun d => ?_) (fun a => hullMap_diagonalEmbedding ι₁ hι₁ a)
    (fun a => hullMap_diagonalEmbedding ι₂ hι₂ a)
  show hullMap ι₁ hι₁ (hullMap (algebraMap K M) hα d) = hullMap ι₂ hι₂ (hullMap (algebraMap K M) hα d)
  rw [hullMap_comp, hullMap_comp]
  exact hullMap_congr _ _ _ _ hι d

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.NonstandardHull

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.CharZeroAmalgamation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness Desingularization.LogResolution.PBasisDegree.ClopenDiagonalNeighborhood

theorem exists_extension_eq_on_isAlgebraic_of_charZero {C N E S : Type*} [Field C] [Field N] [Field E] [Field S] [IsAlgClosed E]
    [IsAlgClosed S] [Algebra C N] [Algebra N E] [Algebra.IsAlgebraic N E] [CharZero C] (f₁ : E →+* S) (τ₀ : N →+* S)
    (hsep : ∀ a : N, IsSeparable C a → f₁ (algebraMap N E a) = τ₀ a) :
    ∃ ρ : E →+* S, (∀ a : N, ρ (algebraMap N E a) = τ₀ a) ∧
      ∀ e : E, (letI := ((algebraMap N E).comp (algebraMap C N)).toAlgebra; IsAlgebraic C e) →
        ρ e = f₁ e := by
  let F := separableClosure C N
  letI : Algebra F S := (τ₀.comp (algebraMap F N)).toAlgebra
  let M := separableClosure F E
  let B := (IsScalarTower.toAlgHom F N E).fieldRange
  have hMB : M ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro e ⟨hM, ⟨a, rfl⟩⟩
    have h1 : IsSeparable F ((IsScalarTower.toAlgHom F N E) a) := mem_separableClosure_iff.mp hM
    have h2 : IsSeparable F a := IsSeparable.of_algHom _ _ h1
    have h3 : IsSeparable C a := IsSeparable.of_algebra_isSeparable_of_isSeparable C h2
    exact IntermediateField.mem_bot.mpr ⟨⟨a, mem_separableClosure_iff.mpr h3⟩, rfl⟩
  let eqv := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F N E)
  let τA : N →ₐ[F] S := { τ₀ with commutes' := fun _ => rfl }
  let τ : B →ₐ[F] S := τA.comp eqv.symm.toAlgHom
  let σ : M →ₐ[F] S :=
    { f₁.comp (algebraMap M E) with
      commutes' := fun c => by
        show f₁ (algebraMap N E (algebraMap F N c)) = τ₀ (algebraMap F N c)
        exact hsep _ (mem_separableClosure_iff.mp c.2) }
  have halg : ∀ e : E, IsAlgebraic B e := by
    intro e
    obtain ⟨q, hq0, hqe⟩ := Algebra.IsAlgebraic.isAlgebraic (R := N) e
    let g : N →+* B := eqv.toRingEquiv.toRingHom
    refine ⟨q.map g, (Polynomial.map_ne_zero_iff g.injective).mpr hq0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap B E).comp g = algebraMap N E := by ext; rfl
    rw [hc, ← Polynomial.aeval_def, hqe]
  obtain ⟨ρ, hρM, hρB⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_extend_of_inf_eq_bot M B hMB halg σ τ
  refine ⟨ρ, fun a => ?_, fun e he => ?_⟩
  · have := hρB (eqv a)
    have e1 : ((eqv a : B) : E) = algebraMap N E a := rfl
    have e2 : τ (eqv a) = τ₀ a := by
      show τA (eqv.symm (eqv a)) = τ₀ a
      rw [AlgEquiv.symm_apply_apply]; rfl
    rw [e1, e2] at this
    exact this
  · letI : Algebra C E := ((algebraMap N E).comp (algebraMap C N)).toAlgebra
    have : IsScalarTower C F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hn : IsSeparable C e := (minpoly.irreducible he.isIntegral).separable
    have hnF : IsSeparable F e := IsSeparable.tower_top F hn
    exact hρM ⟨e, mem_separableClosure_iff.mpr hnF⟩

section
variable {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
  [IsUltrametricDist N] [CompleteSpace N]
  [NormedField Nh] [IsUltrametricDist Nh] [CompleteSpace Nh] [IsAlgClosed Nh]

theorem exists_tensorSpectrum_lift_of_mem_separableDiagonalLocus_charZero [CharP C 0] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hnt : ∃ c : C, 1 < ‖c‖)
    (j : N →+* Nh) (hj : ∀ x, ‖j x‖ = ‖x‖) (x : N ⊗[C] N → ℝ) (hx : x ∈ separableDiagonalLocus C N) :
    ∃ y ∈ tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh, (fun z => y (tensorProductMap j z)) = x := by
  haveI : CharZero C := CharP.charP_to_charZero C
  have hx1 : x 1 = 1 := by
    have := hx.1.2.2 1 1
    rw [← Algebra.TensorProduct.one_def] at this
    simpa using this
  obtain ⟨K, _, _, ψ, hψ⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_normedField_norm_comp_eq x hx.1.1 hx.1.2.1 hx1 (apply_zero_of_mem_tensorSpectrum hx.1) (apply_nonneg_of_mem_tensorSpectrum hx.1)
  obtain ⟨Ω, _, _, _, _, e₀, he₀⟩ := hAmb K
  let ι₁ : N →+* Ω := e₀.comp (ψ.comp Algebra.TensorProduct.includeLeftRingHom)
  let ι₂ : N →+* Ω :=
    e₀.comp (ψ.comp (Algebra.TensorProduct.includeRight (R := C) (A := N) (B := N)).toRingHom)
  have hι₁ : ∀ a, ‖ι₁ a‖ = ‖a‖ := fun a => by
    simp only [ι₁, RingHom.comp_apply, he₀, hψ, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [hx.1.2.2]; simp
  have hι₂ : ∀ a, ‖ι₂ a‖ = ‖a‖ := fun a => by
    simp only [ι₂, RingHom.comp_apply, he₀, hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [hx.1.2.2]; simp
  have hι : ∀ a : N, IsSeparable C a → ι₁ a = ι₂ a := fun a ha => by
    have h0 := hx.2 a ha
    rw [← hψ, norm_eq_zero, map_sub, sub_eq_zero] at h0
    simp only [ι₁, ι₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, h0]
  obtain ⟨S₁, _, _, _, _, f₁, f₂, hf₁, hf₂, hf⟩ := hAm N Nh Ω j ι₁ (fun a => ⟨hj a, hι₁ a⟩)
  letI : Algebra N Nh := j.toAlgebra
  let D0 := algebraicClosure N Nh
  have : IsAlgClosed D0 := IsAlgClosure.isAlgClosed N
  obtain ⟨ρ, hρN, hρC⟩ := exists_extension_eq_on_isAlgebraic_of_charZero (C := C) (N := N) (E := D0) (S := S₁)
    (f₁.comp (algebraMap D0 Nh)) (f₂.comp ι₂) (fun a ha => by
      show f₁ (j a) = f₂ (ι₂ a)
      rw [← hι a ha]
      exact RingHom.congr_fun hf a)
  obtain ⟨c2, hc2⟩ := hnt
  letI : NontriviallyNormedField N := NontriviallyNormedField.ofNormNeOne
    ⟨algebraMap C N c2, by rw [ne_eq, ← norm_eq_zero, norm_algebraMap']; linarith,
      by rw [norm_algebraMap']; exact hc2.ne'⟩
  have hρiso : ∀ e : D0, ‖ρ e‖ = ‖(e : Nh)‖ := by
    intro e
    let v₁ : AbsoluteValue D0 ℝ :=
      { toFun := fun e => ‖ρ e‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (ρ a) (ρ b) }
    let v₂ : AbsoluteValue D0 ℝ :=
      { toFun := fun e => ‖(e : Nh)‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (a : Nh) (b : Nh) }
    have h1 := spectralNorm_unique_field_norm_ext (K := N) (L := D0) (f := v₁) (fun a => by
      show ‖ρ (algebraMap N D0 a)‖ = ‖a‖
      rw [hρN]; exact (hf₂ _).trans (hι₂ a)) e
    have h2 := spectralNorm_unique_field_norm_ext (K := N) (L := D0) (f := v₂) (fun a => by
      show ‖j a‖ = ‖a‖
      exact hj a) e
    exact h1.trans h2.symm
  obtain ⟨S₂, _, _, _, _, h₁, h₂, hh₁, hh₂, hh⟩ :=
    hAm D0 Nh S₁ (algebraMap D0 Nh) ρ (fun e => ⟨rfl, hρiso e⟩)
  let σ₁ : Nh →+* S₂ := h₂.comp f₁
  have hσ₁ : ∀ a, ‖σ₁ a‖ = ‖a‖ := fun a => (hh₂ _).trans (hf₁ a)
  have hagree0 : Set.EqOn σ₁ h₁ (relativeAlgebraicClosure (C := C) j : Set Nh) := by
    intro e he
    rw [SetLike.mem_coe, mem_relativeAlgebraicClosure_iff] at he
    letI : Algebra C Nh := algebraOfEmbedding (C := C) j
    have : IsScalarTower C N Nh := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have heN : IsAlgebraic N e := he.tower_top N
    let e' : D0 := ⟨e, mem_algebraicClosure_iff.mpr heN⟩
    letI : Algebra C D0 := ((algebraMap N D0).comp (algebraMap C N)).toAlgebra
    let ι : D0 →ₐ[C] Nh := { algebraMap D0 Nh with commutes' := fun _ => rfl }
    have he' : IsAlgebraic C e' := (isAlgebraic_algHom_iff ι Subtype.val_injective).mp he
    have h1 := hρC e' he'
    have h2 := RingHom.congr_fun hh e'
    simp only [RingHom.comp_apply] at h1 h2
    show h₂ (f₁ e) = h₁ e
    rw [show h₁ e = h₂ (ρ e') from h2, show ρ e' = f₁ e from h1]
  have hagree : ∀ s ∈ topologicalClosureAlgebraicClosure (C := C) j, σ₁ s = h₁ s := by
    intro s hs
    have hc1 : Continuous σ₁ := (AddMonoidHomClass.isometry_of_norm σ₁ hσ₁).continuous
    have hc2 : Continuous h₁ := (AddMonoidHomClass.isometry_of_norm h₁ hh₁).continuous
    exact hagree0.closure hc1 hc2 hs
  letI : Algebra (topologicalClosureAlgebraicClosure (C := C) j) S₂ := (σ₁.comp (topologicalClosureAlgebraicClosure (C := C) j).subtype).toAlgebra
  let A₁ : Nh →ₐ[topologicalClosureAlgebraicClosure (C := C) j] S₂ := { σ₁ with commutes' := fun _ => rfl }
  let A₂ : Nh →ₐ[topologicalClosureAlgebraicClosure (C := C) j] S₂ := { h₁ with commutes' := fun s => (hagree s s.2).symm }
  let Φ := Algebra.TensorProduct.productMap A₁ A₂
  refine ⟨fun w => ‖Φ w‖, ⟨fun a b => by simp, fun a b => ?_, fun a b => ?_⟩, ?_⟩
  · simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  · simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul, norm_mul]
    exact congrArg₂ _ (hσ₁ a) (hh₁ b)
  funext z
  show ‖Φ (tensorProductMap j z)‖ = x z
  rw [← hψ, ← he₀, ← hf₂, ← hh₂]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [tensorProductMap_tmul]
    simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul]
    show h₂ (f₁ (j a)) * h₁ (j b) = _
    have e1 : f₁ (j a) = f₂ (ι₁ a) := RingHom.congr_fun hf a
    have e2 : h₁ (j b) = h₂ (f₂ (ι₂ b)) := by
      have := RingHom.congr_fun hh (algebraMap N D0 b)
      simp only [RingHom.comp_apply] at this
      rw [hρN] at this
      exact this
    rw [e1, e2, ← map_mul, ← map_mul]
    congr 2
    simp only [ι₁, ι₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end

theorem completeSpace_isAlgClosed_charZero_topologicalClosure {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
    [NormedField Nh] [IsUltrametricDist Nh] [CompleteSpace Nh] [IsAlgClosed Nh]
    [CharP C 0] (j : N →+* Nh) (hj : ∀ x, ‖j x‖ = ‖x‖) (hnt : ∃ c : C, 1 < ‖c‖) :
    CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) ∧ IsAlgClosed (topologicalClosureAlgebraicClosure (C := C) j) ∧ CharP (topologicalClosureAlgebraicClosure (C := C) j) 0 ∧
      ∃ c : topologicalClosureAlgebraicClosure (C := C) j, 1 < ‖c‖ := by
  let _ := algebraOfEmbedding (C := C) j
  have hCN : CharP Nh 0 := charP_of_injective_algebraMap (algebraMap C Nh).injective 0
  have hnorm : ∀ c : C, ‖j (algebraMap C N c)‖ = ‖c‖ := fun c => by rw [hj, norm_algebraMap']
  have hcl : IsClosed ((topologicalClosureAlgebraicClosure (C := C) j : Subfield Nh) : Set Nh) :=
    Subfield.isClosed_topologicalClosure _
  have hcpl : CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) := hcl.completeSpace_coe
  obtain ⟨c, hc⟩ := hnt
  let t : topologicalClosureAlgebraicClosure (C := C) j := ⟨_, algebraMap_mem_topologicalClosureAlgebraicClosure j c⟩
  have ht : 1 < ‖t‖ := by
    show 1 < ‖j (algebraMap C N c)‖
    rw [hnorm]; exact hc
  refine ⟨hcpl, ?_, inferInstance, t, ht⟩
  letI : NontriviallyNormedField (topologicalClosureAlgebraicClosure (C := C) j) :=
    NontriviallyNormedField.ofNormNeOne ⟨t, by rintro h; rw [h, norm_zero] at ht; linarith, ht.ne'⟩
  letI : Algebra (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j) :=
    (Subfield.inclusion (relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure (C := C) j)).toAlgebra
  have hL0 : IsAlgClosed (relativeAlgebraicClosure (C := C) j) :=
    (inferInstance : IsAlgClosure C (algebraicClosure C Nh)).isAlgClosed
  have hdense : DenseRange (algebraMap (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j)) := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    have hy : (y : Nh) ∈ closure (relativeAlgebraicClosure (C := C) j : Set Nh) := y.2
    convert hy using 2
    · ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      · intro hz
        exact ⟨⟨z, relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure j hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  haveI : CharZero (topologicalClosureAlgebraicClosure (C := C) j) := CharP.charP_to_charZero _
  exact IsAlgClosed.of_denseRange hdense

theorem clopenNbhdDiagonalFiniteNontrivialBase_zero_of_amalgamationProperty (hCA : IsConnectedTensorSpectrumAlgClosedNontrivial.{u} 0) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : Desingularization.LogResolution.PBasisDegree.ClopenDiagonalNeighborhood.ClopenNbhdDiagonalFiniteNontrivialBase.{u} 0 := by
  intro C N _ _ _ _ _ _ _ _ U hnt hU hx0
  obtain ⟨Nh, _, _, _, _, j, hj⟩ := hAmb N
  obtain ⟨hcpl, hac, hchr, hntC⟩ := completeSpace_isAlgClosed_charZero_topologicalClosure (C := C) j hj hnt
  have hconn : IsConnected (tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh) := hCA (topologicalClosureAlgebraicClosure (C := C) j) Nh hntC
  have himg : separableDiagonalLocus C N = (fun y z => y (tensorProductMap j z)) '' tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := exists_tensorSpectrum_lift_of_mem_separableDiagonalLocus_charZero hAmb hAm hnt j hj x hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorProductMap_mem_separableDiagonalLocus j hj y hy
  have hpc : IsPreconnected (separableDiagonalLocus C N) := by
    rw [himg]
    exact (hconn.image _ (continuous_comp_tensorProductMap j).continuousOn).isPreconnected
  have hx0M : (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ separableDiagonalLocus C N :=
    ⟨Desingularization.LogResolution.PBasisDegree.TensorSpectrumConnected.norm_lmul_mem_tensorSpectrum, fun a _ => by simp⟩
  exact exists_finset_isSeparable_of_isClopen U hU _ hx0M hx0 hpc

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.SubstSeries.CharZeroAmalgamation

namespace Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness

theorem clopenNbhdDiagonalFiniteExtendsToNontrivialBase (p : ℕ) : ClopenNbhdDiagonalFiniteExtendsToNontrivialBase.{u} p := by
  intro hCF
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    exact Desingularization.LogResolution.PBasisDegree.FullValueGroupHull.clopenNbhdDiagonalFiniteNontrivialBase_of_existsFullValueGroupHull hCF (SubstSeries.NonstandardHull.existsFullValueGroupHull p)
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact SubstSeries.CharZeroAmalgamation.clopenNbhdDiagonalFiniteNontrivialBase_zero_of_amalgamationProperty
        (Desingularization.LogResolution.PBasisDegree.FullValueGroupHull.isConnectedTensorSpectrumAlgClosedNontrivial_of_existsFullValueGroupHull hCF (SubstSeries.NonstandardHull.existsFullValueGroupHull 0)) existsIsometricCompleteAlgClosed amalgamationProperty
    · intro C N _ _ _ _ _ _ _ _ U
      exfalso
      rcases CharP.char_is_prime_or_zero C p with h | h
      · exact hp h
      · omega

end Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization
