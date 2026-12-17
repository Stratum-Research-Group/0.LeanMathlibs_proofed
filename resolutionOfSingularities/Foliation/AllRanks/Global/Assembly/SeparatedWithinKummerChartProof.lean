import Foliation.AllRanks.Global.Assembly.SeparatednessStatements
import Foliation.AllRanks.Global.Assembly.PrincipalizationClauses
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecFirstClauses
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecAutStable
import Foliation.AllRanks.Global.Assembly.ChartGaloisGroup
import Foliation.AllRanks.Global.Assembly.ChartGlueStatements
import Foliation.AllRanks.Global.Assembly.IntegralClosureGaloisStability
import Foliation.Curves.GaloisCharts.DominatingValuationExtension
import Foliation.Curves.GaloisCharts.ValuationConjugacy

open Foliation.Statement CompleteModels
open scoped Pointwise

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly Curves.GaloisCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummer_finite_isGalois [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    {t : ℕ} (h : Fin t → K) (e : Fin t → ℕ) (he : ∀ a, 0 < e a) :
    FiniteDimensional K (IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)}) ∧
    IsGalois K (IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)}) := by
  set S : Set E := {z : E | ∃ a, z ^ e a = ((h a : K) : E)} with hS
  obtain ⟨hfin, hint⟩ := finite_kummerRoots K h e he
  haveI : Finite S := hfin.to_subtype
  haveI hfd : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin hint
  refine ⟨hfd, ?_⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI := isGalois_of_isAlgClosed_of_isAlgebraic K hK
  have hnorm : Normal K (IntermediateField.adjoin K S) := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact kummerField_map_le_of_algEquiv K h e σ z hz
  haveI : Algebra.IsAlgebraic K (IntermediateField.adjoin K S) := Algebra.IsAlgebraic.of_finite _ _
  exact isGalois_iff.2 ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, hnorm⟩

theorem exists_aut_conj_valuationSubring_kummer [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (L : IntermediateField k E) (hKum : IsKummerRadicalExtension K L) (W₁ W₂ : ValuationSubring E)
    (hW : ∀ a : K, (a : E) ∈ W₁ ↔ (a : E) ∈ W₂) :
    ∃ σ : E ≃ₐ[K] E, ∀ x ∈ L, (σ x ∈ W₂ ↔ x ∈ W₁) := by
  obtain ⟨t, h, e, he, -, hL⟩ := hKum
  obtain ⟨hfd, hgal⟩ := kummer_finite_isGalois K hK h e he
  set F := IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)} with hF
  haveI := hfd
  haveI := hgal
  haveI := isGalois_of_isAlgClosed_of_isAlgebraic K hK
  let V₁ : ValuationSubring F := W₁.comap (algebraMap F E)
  let V₂ : ValuationSubring F := W₂.comap (algebraMap F E)
  obtain ⟨τ, hτ⟩ := valuationSubringsConjugateUnderGalois K F V₁ V₂ (fun a => hW a)
  refine ⟨τ.liftNormal E, fun x hx => ?_⟩
  have hxF : x ∈ F := by rw [hL] at hx; exact hx
  have hl := AlgEquiv.liftNormal_commutes τ E ⟨x, hxF⟩
  have hx' : algebraMap F E ⟨x, hxF⟩ = x := rfl
  rw [hx'] at hl
  rw [hl]
  exact hτ ⟨x, hxF⟩

theorem mem_of_forall_aut_fixed [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (x : E) (h : ∀ σ : E ≃ₐ[K] E, σ x = x) : x ∈ K := by
  haveI := isGalois_of_isAlgClosed_of_isAlgebraic K hK
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := E) x).2 h
  have h1 : algebraMap K E a = (a : E) := rfl
  rw [← ha, h1]
  exact a.2

theorem exists_extension_with_domination [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (L : IntermediateField k E) (hKum : IsKummerRadicalExtension K L) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hB : IsAutomorphismStable K B) (P : Ideal B) [hP : P.IsPrime] (O : Subalgebra k E) (hO : (O : Set E) = localizationSet k B P)
    (V : ValuationSubring K) (hV : RingDominates (interSubfield K O : Set K) (V : Set K)) :
    ∃ W : ValuationSubring E, (∀ a : K, (a : E) ∈ W ↔ a ∈ V) ∧ RingDominates (O : Set E) (W : Set E) := by
  classical
  haveI hfin : Finite (chartGaloisGroup K B hB) := finite_chartGaloisGroup K L hKum B hBL hB
  letI := chartGaloisGroupAction K B hB
  have hBO : ∀ b : B, (b : E) ∈ O := fun b => by
    have : (b : E) ∈ (O : Set E) := by
      rw [hO]; exact ⟨b, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩
    exact this
  set C := interSubfield K B with hC
  have hCV : ∀ c : C, (c : K) ∈ V := fun c => hV.1 (hBO ⟨_, c.2⟩)
  letI : Algebra C B := (intersectionInclusion K B).toAlgebra
  have hιE : ∀ c : C, ((algebraMap C B c : B) : E) = ((c : K) : E) := fun _ => rfl
  haveI : IsScalarTower C B E := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have hgs : ∀ (g : chartGaloisGroup K B hB) (b : B), ∃ σ : E ≃ₐ[K] E, ((g • b : B) : E) = σ b := fun g b => by
    obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
    exact ⟨σ, hσ b⟩
  haveI : SMulCommClass (chartGaloisGroup K B hB) C B := ⟨fun g c b => by
    obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
    apply Subtype.ext
    show (((g : B ≃ₐ[k] B) (algebraMap C B c * b) : B) : E) = ((algebraMap C B c : B) : E) * (((g : B ≃ₐ[k] B) b : B) : E)
    rw [hσ, hσ, Subalgebra.coe_mul, map_mul, hιE]
    congr 1
    exact σ.commutes (c : K)⟩
  haveI : Algebra.IsInvariant C B (chartGaloisGroup K B hB) := ⟨fun b hb => by
    have hfix : ∀ σ : E ≃ₐ[K] E, σ (b : E) = b := fun σ => by
      have := hb ⟨restrictAlgEquivHom K B hB σ, σ, rfl⟩
      exact congrArg Subtype.val this
    exact ⟨⟨⟨_, mem_of_forall_aut_fixed K hK (b : E) hfix⟩, b.2⟩, Subtype.ext rfl⟩⟩

  obtain ⟨W₀, hW₀⟩ := exists_valuationSubring_comap_algebraMap_eq (L := E) V
  have hW₀' : ∀ a : K, (a : E) ∈ W₀ ↔ a ∈ V := hW₀
  have hBW₀ : ∀ b : B, (b : E) ∈ W₀ := by
    intro b
    haveI : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B (chartGaloisGroup K B hB)
    have hint : IsIntegral C b := Algebra.IsIntegral.isIntegral b
    have hint' : IsIntegral C (algebraMap B E b) := IsIntegral.algebraMap hint
    exact mem_valuationSubring_of_isIntegral (R := C) W₀ (fun c => (hW₀' (c : K)).2 (hCV c)) _ hint'

  let φ : B →+* W₀ := (algebraMap B E).codRestrict W₀ hBW₀
  let P' : Ideal B := (IsLocalRing.maximalIdeal W₀).comap φ
  have hP'mem : ∀ b : B, b ∈ P' ↔ ¬ ((b : E) ≠ 0 ∧ (b : E)⁻¹ ∈ W₀) := by
    intro b
    show φ b ∈ IsLocalRing.maximalIdeal W₀ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (valuationSubring_isUnit_mk_iff W₀ _ (hBW₀ b))
  haveI : P'.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal W₀)
  have hunder : P'.under C = P.under C := by
    ext c
    show algebraMap C B c ∈ P' ↔ algebraMap C B c ∈ P
    rw [hP'mem, mem_ideal_iff_isNonunitIn_localizationSet B P, ← hO, hιE]
    have hd := hV.2 (c : K) (hBO ⟨_, c.2⟩)
    have e1 : IsNonunitIn (interSubfield K O : Set K) (c : K) ↔ IsNonunitIn (O : Set E) ((c : K) : E) := by
      unfold IsNonunitIn
      apply or_congr
      · constructor
        · intro h0; rw [h0]; rfl
        · intro h0; exact Subtype.ext h0
      · rw [← IntermediateField.coe_inv]; exact Iff.rfl
    rw [← e1, hd]
    unfold IsNonunitIn
    rw [← IntermediateField.coe_inv, hW₀']
    have hz : ((c : K) : E) = 0 ↔ (c : K) = 0 :=
      ⟨fun h0 => Subtype.ext h0, fun h0 => by rw [h0]; rfl⟩
    rw [ne_eq, hz, SetLike.mem_coe]
    tauto
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B (chartGaloisGroup K B hB) P' P hunder
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
  have hσ' : ∀ x : B, ((g • x : B) : E) = σ x := fun x => hσ x
  have hσi : ∀ b : B, ((g⁻¹ • b : B) : E) = σ.symm b := by
    intro b
    calc ((g⁻¹ • b : B) : E) = σ.symm (σ ((g⁻¹ • b : B) : E)) := (σ.symm_apply_apply _).symm
      _ = σ.symm ((g • g⁻¹ • b : B) : E) := by rw [hσ']
      _ = σ.symm b := by rw [smul_inv_smul]

  let W : ValuationSubring E := W₀.comap ((σ.symm : E ≃ₐ[K] E) : E →+* E)
  have hWmem : ∀ y, y ∈ W ↔ σ.symm y ∈ W₀ := fun y => ValuationSubring.mem_comap
  refine ⟨W, fun a => ?_, ?_⟩
  · rw [hWmem]
    rw [show σ.symm (a : E) = (a : E) from σ.symm.commutes a]
    exact hW₀' a
  · rw [hO]
    have hBW : ∀ b : B, (b : E) ∈ W := fun b => by
      rw [hWmem, ← hσi]; exact hBW₀ _
    refine ringDominates_localizationSet_of_centre B P W hBW fun b => ?_
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP'mem, hσi]
    have e2 : (b : E)⁻¹ ∈ (W : Set E) ↔ (σ.symm (b : E))⁻¹ ∈ W₀ := by
      rw [SetLike.mem_coe, hWmem, map_inv₀]
    unfold IsNonunitIn
    rw [e2, ne_eq, map_eq_zero_iff _ σ.symm.injective]
    tauto

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem separatedWithinKummerChart_of_resolvedLocalRingsSmoothStableCover (h7 : ResolvedLocalRingsSmoothStableCover.{u}) : SeparatedWithinKummerChart.{u} := by
  intro R hR P hP k E _ _ _ _ _ _ K hK L hKL hKum D hD hDi hDK hDL f hf hσ O₁ hO₁ O₂ hO₂ V hV hd₁ hd₂
  classical
  obtain ⟨n, Eq, r, x, hE, hmemE, -⟩ := h7 R hR P hP k E K hK D hD hDi hDK f hf hσ
  have hOL : ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, ∀ z ∈ O, z ∈ L := by
    intro O hO z hz
    obtain ⟨a, ha, b, hb, -, rfl⟩ := resolvedLocalRingsInFractionField R hR P hP k E K hK D hD hDi hDK f hf hσ O hO z hz
    exact L.div_mem (hDL ha) (hDL hb)
  have hext : ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (interSubfield K O : Set K) (V : Set K) →
      ∃ W : ValuationSubring E, (∀ a : K, (a : E) ∈ W ↔ a ∈ V) ∧ RingDominates (O : Set E) (W : Set E) := by
    intro O hO hd
    obtain ⟨q, Q, hQ, hOQ⟩ := (hmemE O).1 hO
    have hBO : ∀ b ∈ Eq q, b ∈ O := fun b hb => by
      have : b ∈ (O : Set E) := by
        rw [hOQ]; exact ⟨⟨b, hb⟩, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), by simp⟩
      exact this
    haveI := hQ
    exact exists_extension_with_domination K hK L hKum (Eq q) (fun b hb => hOL O hO b (hBO b hb)) (hE q).2.2.2.1 Q O hOQ V hd
  obtain ⟨W₁, hW₁, hdom₁⟩ := hext O₁ hO₁ hd₁
  obtain ⟨W₂, hW₂, hdom₂⟩ := hext O₂ hO₂ hd₂
  obtain ⟨σ, hσW⟩ := exists_aut_conj_valuationSubring_kummer K hK L hKum W₁ W₂ (fun a => (hW₁ a).trans (hW₂ a).symm)
  have hLσ : ∀ τ : E ≃ₐ[K] E, ∀ z ∈ L, τ z ∈ L := by
    obtain ⟨t, h, e, -, -, hL⟩ := hKum
    intro τ z hz
    rw [hL] at hz ⊢
    exact kummerField_map_le_of_algEquiv K h e τ z hz
  let σ' : E ≃ₐ[k] E := (σ.symm).restrictScalars k
  have hσ'D : D.map σ'.toAlgHom = D := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hDK σ.symm y hy
    · intro y hy
      refine ⟨σ y, hDK σ y hy, ?_⟩
      show σ.symm (σ y) = y
      exact σ.symm_apply_apply y
  have hσ'f : ∃ u ∈ D, σ' (f : E) = u * f := hσ σ.symm
  have hO₂' := resolvedLocalRingsAutStable R hR P hP k E K hK D hD hDi hDK f hf hσ σ' hσ'D hσ'f O₂ hO₂
  have hmem' : ∀ y : E, y ∈ O₂.map σ'.toAlgHom ↔ σ y ∈ O₂ := by
    intro y
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      show σ (σ.symm z) ∈ O₂
      rw [AlgEquiv.apply_symm_apply]; exact hz
    · intro hy
      refine ⟨σ y, hy, ?_⟩
      show σ.symm (σ y) = y
      exact AlgEquiv.symm_apply_apply σ y
  have hmapL : ∀ y ∈ O₂.map σ'.toAlgHom, y ∈ L := by
    intro y hy
    have h1 := hLσ σ.symm _ (hOL O₂ hO₂ _ ((hmem' y).1 hy))
    rwa [AlgEquiv.symm_apply_apply] at h1
  have hdom₂' : RingDominates ((O₂.map σ'.toAlgHom : Subalgebra k E) : Set E) (W₁ : Set E) := by
    constructor
    · intro y hy
      exact (hσW y (hmapL y hy)).1 (hdom₂.1 ((hmem' y).1 hy))
    · intro y hy
      have hyL := hmapL y hy
      have hnu1 : IsNonunitIn ((O₂.map σ'.toAlgHom : Subalgebra k E) : Set E) y ↔
          IsNonunitIn (O₂ : Set E) (σ y) := by
        unfold IsNonunitIn
        rw [SetLike.mem_coe, SetLike.mem_coe, hmem', map_inv₀, map_eq_zero_iff _ σ.injective]
      have hnu2 : IsNonunitIn (W₂ : Set E) (σ y) ↔ IsNonunitIn (W₁ : Set E) y := by
        unfold IsNonunitIn
        rw [map_eq_zero_iff _ σ.injective, SetLike.mem_coe, SetLike.mem_coe, ← map_inv₀,
          hσW _ (L.inv_mem hyL)]
      rw [hnu1, hdom₂.2 (σ y) ((hmem' y).1 hy), hnu2]
  have hW₁k : ∀ c : k, algebraMap k E c ∈ W₁ := by
    intro c
    have h1 := (hW₁ (algebraMap k K c)).2 (hV c)
    rwa [IsScalarTower.algebraMap_apply k K E c]
  have heq : O₁ = O₂.map σ'.toAlgHom :=
    resolvedLocalRingsSeparated R hR P hP k E K hK D hD hDi hDK f hf hσ W₁ hW₁k O₁ hO₁ _ hO₂' hdom₁ hdom₂'
  ext a
  show ((a : K) : E) ∈ O₁ ↔ ((a : K) : E) ∈ O₂
  rw [heq, hmem', show σ ((a : K) : E) = ((a : K) : E) from σ.commutes a]

end Foliation.AllRanks.Global.Assembly
