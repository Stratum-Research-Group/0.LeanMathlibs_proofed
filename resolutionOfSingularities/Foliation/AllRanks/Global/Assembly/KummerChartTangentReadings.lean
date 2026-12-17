import Foliation.AllRanks.Global.Assembly.KummerChartFunctionField

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def derivationRestrictIntermediateField (L : IntermediateField k E) (θ : Derivation k E E) (hθ : ∀ z ∈ L, θ z ∈ L) :
    Derivation k L L :=
  Derivation.mk'
    { toFun := fun z => ⟨θ z, hθ z z.2⟩
      map_add' := fun x y => Subtype.ext (map_add θ (x : E) y)
      map_smul' := fun c x => Subtype.ext (θ.map_smul c (x : E)) }
    (fun x y => Subtype.ext (by
      show θ ((x : E) * y) = (x : E) * θ y + (y : E) * θ x
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]))

theorem derivationRestrictIntermediateField_coe (L : IntermediateField k E) (θ : Derivation k E E) (hθ : ∀ z ∈ L, θ z ∈ L) (z : L) :
    ((derivationRestrictIntermediateField L θ hθ z : L) : E) = θ z := rfl

theorem derivation_sum_smul_apply' {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} (c : Fin n → A)
    (f : Fin n → Derivation R A A) (a : A) : (∑ i, c i • f i) a = ∑ i, c i * f i a := by
  rw [InvariantIdeals.derivation_finsetSum_apply]
  rfl

theorem inF_eq_foliationOn [CharZero k] (K L : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKL : K ≤ L)
    (hKum : IsKummerRadicalExtension K L) (F : Submodule K (Derivation k K K)) (B : Subalgebra k E)
    (hBL : B ≤ L.toSubalgebra) (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) :
    letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    derivationsInBaseChange (baseFieldToChartFunctionField K L hKL B hBL hfrac) F = foliationOn K F B := by
  letI := specFunctionFieldAlgebra B
  letI := specFunctionFieldKAlgebra k B
  set e := fieldEquivFunctionFieldSpec L B hBL hfrac with he_def
  have he : ∀ c : k, e (algebraMap k L c) = algebraMap k (Spec (.of B)).functionField c :=
    fieldEquivFunctionFieldSpec_algebraMap L B hBL hfrac
  have he' : ∀ c : k, e.symm (algebraMap k (Spec (.of B)).functionField c) = algebraMap k L c := fun c => by
    rw [← he c, RingEquiv.symm_apply_apply]
  have hLE : Algebra.IsAlgebraic L E := isAlgebraic_of_le_intermediateField K L hKL hK
  have hjB : ∀ b : B, algebraMap B (Spec (.of B)).functionField b = e (subalgebraToIntermediateField L B hBL b) := fun b =>
    (fieldEquivFunctionFieldSpec_subalgebraToIntermediateField L B hBL hfrac b).symm
  ext V
  constructor
  · rintro ⟨η, hη, hηV⟩
    have key : ∃ θ ∈ extendedFoliation K F, ∀ z : L, θ (z : E) = ((e.symm (η (e z)) : L) : E) := by
      clear hηV
      induction hη using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨D, hD, hxD⟩ := hx
        let dL : Derivation k L L := Curves.GaloisCharts.transportDerivation k e.symm he' x
        have hdL : ∀ w, dL (e.symm w) = e.symm (x w) := fun w => Curves.GaloisCharts.transportDerivation_apply k e.symm he' x w
        obtain ⟨θ, hθ⟩ := InvariantIdeals.exists_derivation_extension L hLE dL
        have hθz : ∀ z : L, θ (z : E) = ((e.symm (x (e z)) : L) : E) := fun z => by
          rw [hθ, ← hdL, RingEquiv.symm_apply_apply]
        refine ⟨θ, Submodule.subset_span ⟨D, hD, fun a => ?_⟩, hθz⟩
        have h1 := hθz (IntermediateField.inclusion hKL a)
        have h2 : e (IntermediateField.inclusion hKL a) = baseFieldToChartFunctionField K L hKL B hBL hfrac a := rfl
        rw [h2, hxD, baseFieldToChartFunctionField_apply, RingEquiv.symm_apply_apply] at h1
        exact h1
      | zero => exact ⟨0, Submodule.zero_mem _, fun z => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨θ, hθ, hθz⟩ := hx
        obtain ⟨θ', hθ', hθz'⟩ := hy
        exact ⟨θ + θ', Submodule.add_mem _ hθ hθ', fun z => by simp [hθz, hθz']⟩
      | smul c x _ hx =>
        obtain ⟨θ, hθ, hθz⟩ := hx
        refine ⟨((e.symm c : L) : E) • θ, Submodule.smul_mem _ _ hθ, fun z => ?_⟩
        rw [Derivation.smul_apply, hθz, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
        rfl
    obtain ⟨θ, hθ, hθz⟩ := key
    refine ⟨θ, hθ, fun s => ?_⟩
    have h1 := hθz (subalgebraToIntermediateField L B hBL s)
    rw [← hjB, hηV, hjB, RingEquiv.symm_apply_apply] at h1
    exact h1
  · rintro ⟨θ, hθ, hθV⟩
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hθ
    have hg : ∀ i, ∃ D ∈ F, ∀ a : K, (g i : Derivation k E E) (a : E) = ((D a : K) : E) := fun i => (g i).2
    choose D hD hDa using hg
    have pres : ∀ i, ∀ z ∈ L, (g i : Derivation k E E) z ∈ L := fun i =>
      derivation_mapsTo_kummerField K L hKum (g i) (D i) (hDa i)
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
      (LinearMap.ker_eq_bot.2 (algebraMap L E).injective)
    have hpL : ∀ w : L, p (w : E) = w := fun w => by
      have := congrArg (fun q : L →ₗ[L] L => q w) hp
      simpa using this
    have hpmul : ∀ (w : L) (x : E), p ((w : E) * x) = w * p x := fun w x => by
      have : (w : E) * x = w • x := by rw [Algebra.smul_def]; rfl
      rw [this, p.map_smul, smul_eq_mul]
    let T : Fin n → Derivation k (Spec (.of B)).functionField (Spec (.of B)).functionField :=
      fun i => Curves.GaloisCharts.transportDerivation k e he (derivationRestrictIntermediateField L (g i) (pres i))
    have hT : ∀ i z, T i (e z) = e (derivationRestrictIntermediateField L (g i) (pres i) z) := fun i z =>
      Curves.GaloisCharts.transportDerivation_apply k e he _ z
    refine ⟨∑ i, e (p (f i)) • T i, ?_, fun b => ?_⟩
    · refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨D i, hD i, fun a => ?_⟩))
      rw [baseFieldToChartFunctionField_apply, baseFieldToChartFunctionField_apply, hT]
      congr 1
      apply Subtype.ext
      rw [derivationRestrictIntermediateField_coe]
      exact hDa i a
    · rw [hjB, hjB, derivation_sum_smul_apply']
      simp only [hT, ← map_mul, ← map_sum]
      congr 1
      apply Subtype.ext
      have h1 : ((V b : B) : E) = θ (b : E) := (hθV b).symm
      have h2 : ((subalgebraToIntermediateField L B hBL (V b) : L) : E) = ((V b : B) : E) := rfl
      rw [h2, h1, ← hfg, derivation_sum_smul_apply']
      have h3 : p (∑ i, f i * (g i : Derivation k E E) (b : E)) =
          ∑ i, p (f i) * derivationRestrictIntermediateField L (g i) (pres i) (subalgebraToIntermediateField L B hBL b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have : f i * (g i : Derivation k E E) (b : E) = ((derivationRestrictIntermediateField L (g i) (pres i) (subalgebraToIntermediateField L B hBL b) : L) : E) * f i := by
          rw [derivationRestrictIntermediateField_coe, mul_comm]; rfl
        rw [this, hpmul, mul_comm]
      have h4 : ((p (∑ i, f i * (g i : Derivation k E E) (b : E)) : L) : E) = ∑ i, f i * (g i : Derivation k E E) (b : E) := by
        have hmem : ∑ i, f i * (g i : Derivation k E E) (b : E) = ((⟨_, (V b).2 |> fun h => hBL h⟩ : L) : E) := by
          rw [← derivation_sum_smul_apply', hfg, hθV]
        rw [hmem, hpL]
      rw [← h4, h3]

theorem logFoliationOnChart_eq_logFoliationOn [CharZero k] (K L : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKL : K ≤ L)
    (hKum : IsKummerRadicalExtension K L) (F : Submodule K (Derivation k K K)) (B : Subalgebra k E)
    (hBL : B ≤ L.toSubalgebra) (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) {r : ℕ} (x : Fin r → B) :
    letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    logFoliationOnChart (baseFieldToChartFunctionField K L hKL B hBL hfrac) F x = logFoliationOn K F B x := by
  letI := specFunctionFieldAlgebra B
  letI := specFunctionFieldKAlgebra k B
  unfold logFoliationOnChart logFoliationOn
  rw [inF_eq_foliationOn K L hK hKL hKum F B hBL hfrac]

end Foliation.AllRanks.Global.Assembly
