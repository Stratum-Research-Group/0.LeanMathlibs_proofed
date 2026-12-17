import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts

universe u

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def restrictAlgEquivOfStable (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) (σ : E ≃ₐ[K] E) :
    B ≃ₐ[k] B where
  toFun b := ⟨σ b, hB σ b b.2⟩
  invFun b := ⟨σ.symm b, hB σ.symm b b.2⟩
  left_inv b := Subtype.ext (σ.symm_apply_apply (b : E))
  right_inv b := Subtype.ext (σ.apply_symm_apply (b : E))
  map_mul' a b := Subtype.ext (map_mul σ (a : E) b)
  map_add' a b := Subtype.ext (map_add σ (a : E) b)
  commutes' c := Subtype.ext (by
    show σ (algebraMap k E c) = algebraMap k E c
    rw [IsScalarTower.algebraMap_apply k K E]
    exact σ.commutes _)

theorem restrictAlgEquivOfStable_apply (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) (σ : E ≃ₐ[K] E)
    (b : B) : ((restrictAlgEquivOfStable K B hB σ b : B) : E) = σ b := rfl

def restrictAlgEquivHom (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) :
    (E ≃ₐ[K] E) →* (B ≃ₐ[k] B) where
  toFun := restrictAlgEquivOfStable K B hB
  map_one' := by ext b; rfl
  map_mul' σ τ := by ext b; rfl

abbrev chartGaloisGroup (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) : Subgroup (B ≃ₐ[k] B) :=
  (restrictAlgEquivHom K B hB).range

theorem exists_algEquiv_of_mem_chartGaloisGroup (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) (g : chartGaloisGroup K B hB) :
    ∃ σ : E ≃ₐ[K] E, ∀ b : B, (((g : B ≃ₐ[k] B) b : B) : E) = σ b := by
  obtain ⟨σ, hσ⟩ := g.2
  exact ⟨σ, fun b => by rw [← hσ]; rfl⟩

@[instance_reducible] def chartGaloisGroupAction (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) :
    MulSemiringAction (chartGaloisGroup K B hB) B where
  smul g b := (g : B ≃ₐ[k] B) b
  one_smul b := rfl
  mul_smul g h b := rfl
  smul_zero g := map_zero (g : B ≃ₐ[k] B)
  smul_add g a b := map_add (g : B ≃ₐ[k] B) a b
  smul_one g := map_one (g : B ≃ₐ[k] B)
  smul_mul g a b := map_mul (g : B ≃ₐ[k] B) a b

theorem chartGaloisGroupAction_smul (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) (g : chartGaloisGroup K B hB)
    (b : B) : @HSMul.hSMul _ _ _ (@instHSMul _ _ (chartGaloisGroupAction K B hB).toSMul) g b = (g : B ≃ₐ[k] B) b := rfl

theorem chartGaloisGroup_smulCommClass (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) :
    @SMulCommClass (chartGaloisGroup K B hB) k B (chartGaloisGroupAction K B hB).toSMul _ :=
  @SMulCommClass.mk _ _ _ (chartGaloisGroupAction K B hB).toSMul _ (fun g c b => map_smul (g : B ≃ₐ[k] B) c b)

theorem chartGaloisGroup_mul_comm (K L : IntermediateField k E) (hab : IsAbelianOverSubfield K L) (B : Subalgebra k E)
    (hBL : B ≤ L.toSubalgebra) (hB : IsAutomorphismStable K B) (g h : chartGaloisGroup K B hB) : g * h = h * g := by
  obtain ⟨σ, hσ⟩ := g.2
  obtain ⟨τ, hτ⟩ := h.2
  apply Subtype.ext
  ext b
  show (((g : B ≃ₐ[k] B) ((h : B ≃ₐ[k] B) b) : B) : E) = (((h : B ≃ₐ[k] B) ((g : B ≃ₐ[k] B) b) : B) : E)
  rw [← hσ, ← hτ]
  exact hab σ τ b (hBL b.2)

@[instance_reducible] def chartGaloisGroupCommGroup (K L : IntermediateField k E) (hab : IsAbelianOverSubfield K L) (B : Subalgebra k E)
    (hBL : B ≤ L.toSubalgebra) (hB : IsAutomorphismStable K B) : CommGroup (chartGaloisGroup K B hB) :=
  { (inferInstance : Group (chartGaloisGroup K B hB)) with mul_comm := chartGaloisGroup_mul_comm K L hab B hBL hB }

theorem finite_kummerRoots (K : IntermediateField k E) {t : ℕ} (h : Fin t → K) (e : Fin t → ℕ) (he : ∀ a, 0 < e a) :
    Set.Finite {z : E | ∃ a, z ^ e a = ((h a : K) : E)} ∧
      ∀ z ∈ {z : E | ∃ a, z ^ e a = ((h a : K) : E)}, _root_.IsIntegral K z := by
  classical
  letI : Algebra K E := K.toAlgebra
  letI : Module.IsTorsionFree K E := DivisionSemiring.to_moduleIsTorsionFree
  have hmon : ∀ a, (Polynomial.X ^ e a - Polynomial.C (h a) : Polynomial K).Monic := fun a =>
    Polynomial.monic_X_pow_sub_C _ (he a).ne'
  constructor
  · refine (Set.finite_iUnion (fun a => ((Polynomial.X ^ e a - Polynomial.C (h a) : Polynomial K).rootSet_finite E))).subset ?_
    rintro z ⟨a, hz⟩
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨(hmon a).ne_zero, ?_⟩
    simp [hz]
  · rintro z ⟨a, hz⟩
    exact ⟨_, hmon a, by simp [Polynomial.eval₂_sub, hz]⟩

theorem finite_chartGaloisGroup (K L : IntermediateField k E) (hKum : IsKummerRadicalExtension K L) (B : Subalgebra k E)
    (hBL : B ≤ L.toSubalgebra) (hB : IsAutomorphismStable K B) : Finite (chartGaloisGroup K B hB) := by
  classical
  obtain ⟨t, h, e, he, -, hL⟩ := hKum
  set S : Set E := {z : E | ∃ a, z ^ e a = ((h a : K) : E)}
  obtain ⟨hfin, hint⟩ := finite_kummerRoots K h e he
  haveI : Finite S := hfin.to_subtype
  let L' : IntermediateField K E := IntermediateField.adjoin K S
  haveI : FiniteDimensional K L' := IntermediateField.finiteDimensional_adjoin hint
  have hBL' : ∀ b : B, (b : E) ∈ L' := fun b => by
    have := hBL b.2
    rw [hL] at this
    exact this
  let φ : chartGaloisGroup K B hB → (L' →ₐ[K] E) := fun g => (Classical.choose (exists_algEquiv_of_mem_chartGaloisGroup K B hB g)).toAlgHom.comp L'.val
  have hφ : Function.Injective φ := by
    intro g g' hgg
    apply Subtype.ext
    ext b
    rw [Classical.choose_spec (exists_algEquiv_of_mem_chartGaloisGroup K B hB g) b, Classical.choose_spec (exists_algEquiv_of_mem_chartGaloisGroup K B hB g') b]
    have := congrArg (fun ψ : L' →ₐ[K] E => ψ ⟨b, hBL' b⟩) hgg
    simpa [φ] using this
  exact Finite.of_injective φ hφ

theorem isGalois_of_isAlgClosed_of_isAlgebraic [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) :
    IsGalois K E := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsAlgClosure K E := ⟨inferInstance, hK⟩
  exact isGalois_iff.2 ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, inferInstance⟩

def restrictToInvariants (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) :
    letI := chartGaloisGroupAction K B hB
    interSubfield K B →+* FixedPoints.subring B (chartGaloisGroup K B hB) :=
  letI := chartGaloisGroupAction K B hB
  { toFun := fun a => ⟨⟨((a : K) : E), a.2⟩, fun g => by
      obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
      apply Subtype.ext
      rw [chartGaloisGroupAction_smul, hσ]
      exact σ.commutes (a : K)⟩
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl }

theorem restrictToInvariants_coe (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) (a : interSubfield K B) :
    letI := chartGaloisGroupAction K B hB
    (((restrictToInvariants K B hB a : FixedPoints.subring B (chartGaloisGroup K B hB)) : B) : E) = ((a : K) : E) := rfl

theorem restrictToInvariants_bijective [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (B : Subalgebra k E) (hB : IsAutomorphismStable K B) :
    Function.Bijective (restrictToInvariants K B hB) := by
  letI := chartGaloisGroupAction K B hB
  haveI := isGalois_of_isAlgClosed_of_isAlgebraic K hK
  constructor
  · intro a a' h
    have := congrArg (fun x : FixedPoints.subring B (chartGaloisGroup K B hB) => ((x : B) : E)) h
    exact Subtype.ext (Subtype.ext this)
  · rintro ⟨x, hx⟩
    have hfix : ∀ σ : E ≃ₐ[K] E, σ (x : E) = x := fun σ => by
      have := hx ⟨restrictAlgEquivHom K B hB σ, σ, rfl⟩
      exact congrArg Subtype.val this
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := E) (x : E)).2 hfix
    have haB : (a : E) ∈ B := by
      have : algebraMap K E a = (a : E) := rfl
      rw [← this, ha]; exact x.2
    refine ⟨⟨a, haB⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact ha

end Foliation.AllRanks.Global.Assembly
