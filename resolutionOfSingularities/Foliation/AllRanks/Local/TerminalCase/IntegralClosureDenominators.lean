import Foliation.AllRanks.Local.TerminalCase.Statement.ChartData
import Foliation.AllRanks.Local.TerminalCase.FrameExpansionOfDerivation
import Foliation.AllRanks.Local.TerminalCase.HomogeneousClasses
import Foliation.CodimOne.CurvesInputs.NormalizationEssFiniteType
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable abbrev paramField (S : StrictHenselianSetting k Ω E) : IntermediateField S.functionField E := IntermediateField.adjoin S.functionField (Set.range S.regularParams)

theorem mem_Ash {z : E} : z ∈ normalizationInParams S ↔ IsIntegral S.affineRing z ∧ z ∈ paramField S := Iff.rfl

theorem A_le_O (hS : S.IsStandardRings) : S.affineRing ≤ S.localRing := fun a ha => by
  show a ∈ (S.localRing : Set E)
  rw [hS.localRing_eq]
  exact ⟨⟨a, ha⟩, 1, fun h => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem mem_boundaryNormalization_iff (hS : S.IsStandardRings) {z : E} : z ∈ S.kummerNormalization ↔
    z ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∧ IsIntegral S.localRing z := by
  show z ∈ (S.kummerNormalization : Set E) ↔ _
  rw [hS.kummerNormalization_eq]; rfl

theorem mem_paramField_of_mem_boundaryNormalization (hS : S.IsStandardRings) {z : E} (hz : z ∈ S.kummerNormalization) : z ∈ paramField S :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩) ((mem_boundaryNormalization_iff hS).1 hz).1

theorem A_le_Ash (hS : S.IsStandardRings) : S.affineRing ≤ normalizationInParams S := fun a ha =>
  mem_Ash.2 ⟨isIntegral_algebraMap (x := (⟨a, ha⟩ : S.affineRing)), (paramField S).algebraMap_mem ⟨a, hS.affineRing_le ha⟩⟩

theorem Ash_le_boundaryNormalization (hS : S.IsStandardRings) : normalizationInParams S ≤ S.kummerNormalization := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_Ash.1 hz
  refine (mem_boundaryNormalization_iff hS).2 ⟨?_, ?_⟩
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : paramField S ≤ _) h2
    rintro _ ⟨i, rfl⟩
    exact ((mem_boundaryNormalization_iff hS).1 (hS.regularParams_mem i)).1
  · letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (A_le_O hS)).toRingHom.toAlgebra
    haveI : IsScalarTower S.affineRing S.localRing E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact h1.tower_top

theorem memRingOutsidePrime_one (hS : S.IsStandardRings) : MemRingOutsidePrime S 1 :=
  ⟨1, rfl, fun h => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩

theorem memRingOutsidePrime_mul (hS : S.IsStandardRings) {s t : E} (hs : MemRingOutsidePrime S s) (ht : MemRingOutsidePrime S t) : MemRingOutsidePrime S (s * t) := by
  obtain ⟨a, rfl, ha⟩ := hs
  obtain ⟨b, rfl, hb⟩ := ht
  exact ⟨a * b, rfl, fun h => (hS.centrePrime_isPrime.mem_or_mem h).elim ha hb⟩

theorem memRingOutsidePrime_mem_A {s : E} (hs : MemRingOutsidePrime S s) : s ∈ S.affineRing := by
  obtain ⟨a, rfl, -⟩ := hs; exact a.2

theorem memRingOutsidePrime_ne_zero {s : E} (hs : MemRingOutsidePrime S s) : s ≠ 0 := by
  obtain ⟨a, rfl, ha⟩ := hs
  intro h
  exact ha ((Subtype.ext h : a = 0) ▸ S.centrePrime.zero_mem)

theorem memRingOutsidePrime_inv_mem_O (hS : S.IsStandardRings) {s : E} (hs : MemRingOutsidePrime S s) : s⁻¹ ∈ S.localRing := by
  obtain ⟨a, rfl, ha⟩ := hs
  show _ ∈ (S.localRing : Set E)
  rw [hS.localRing_eq]
  exact ⟨1, a, ha, by simp⟩

theorem exists_denominator_of_mem_O (hS : S.IsStandardRings) {z : E} (hz : z ∈ S.localRing) : ∃ s, MemRingOutsidePrime S s ∧ s * z ∈ S.affineRing := by
  have hz' : z ∈ (S.localRing : Set E) := hz
  rw [hS.localRing_eq] at hz'
  obtain ⟨a, b, hb, rfl⟩ := hz'
  have hb' : MemRingOutsidePrime S (b : E) := ⟨b, rfl, hb⟩
  refine ⟨b, hb', ?_⟩
  rw [mul_div_cancel₀ _ (memRingOutsidePrime_ne_zero hb')]; exact a.2

theorem exists_denominator_of_mem_boundaryNormalization (hS : S.IsStandardRings) {z : E} (hz : z ∈ S.kummerNormalization) : ∃ s, MemRingOutsidePrime S s ∧ s * z ∈ normalizationInParams S := by
  haveI := hS.centrePrime_isPrime
  letI : Algebra S.affineRing S.localRing := (Subalgebra.inclusion (A_le_O_of_isStandardRings hS)).toRingHom.toAlgebra
  haveI : IsScalarTower S.affineRing S.localRing E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := CodimOne.CurvesInputs.O_isLocalization_A_centrePrime hS
  obtain ⟨⟨m, hm⟩, hmi⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization S.centrePrime.primeCompl z ((mem_boundaryNormalization_iff hS).1 hz).2
  refine ⟨m, ⟨m, rfl, hm⟩, mem_Ash.2 ⟨hmi, ?_⟩⟩
  exact (paramField S).mul_mem ((paramField S).algebraMap_mem ⟨m, hS.affineRing_le m.2⟩) (mem_paramField_of_mem_boundaryNormalization hS hz)

theorem exists_common_denominator (hS : S.IsStandardRings) (B : Subalgebra k E) (hAB : S.affineRing ≤ B) {ι : Type*} [Finite ι] (z : ι → E)
    (hz : ∀ i, ∃ s, MemRingOutsidePrime S s ∧ s * z i ∈ B) : ∃ s, MemRingOutsidePrime S s ∧ ∀ i, s * z i ∈ B := by
  classical
  haveI := Fintype.ofFinite ι
  suffices h : ∀ t : Finset ι, ∃ s, MemRingOutsidePrime S s ∧ ∀ i ∈ t, s * z i ∈ B by
    obtain ⟨s, hs, h⟩ := h Finset.univ
    exact ⟨s, hs, fun i => h i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1, memRingOutsidePrime_one hS, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a t _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨s', hs', h'⟩ := hz a
    refine ⟨s * s', memRingOutsidePrime_mul hS hs hs', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_assoc]; exact B.mul_mem (hAB (memRingOutsidePrime_mem_A hs)) h'
    · rw [mul_right_comm]; exact B.mul_mem (h i hi) (hAB (memRingOutsidePrime_mem_A hs'))

theorem le_adjoinInverse (B : Subalgebra k E) (g : E) : B ≤ adjoinInverse B g := fun _ hz =>
  Algebra.subset_adjoin (Or.inl hz)

theorem inv_mem_adjoinInverse (B : Subalgebra k E) (g : E) : g⁻¹ ∈ adjoinInverse B g := Algebra.subset_adjoin (Or.inr rfl)

theorem mem_adjoinInverse_of (B : Subalgebra k E) {g s t z : E} (hg : g = s * t) (hg0 : g ≠ 0) (ht : t ∈ B)
    (hz : s * z ∈ B) : z ∈ adjoinInverse B g := by
  have e : z = (s * z) * t * g⁻¹ := by
    rw [hg] at hg0 ⊢
    have h1 : s ≠ 0 := left_ne_zero_of_mul hg0
    have h2 : t ≠ 0 := right_ne_zero_of_mul hg0
    field_simp
  rw [e]
  exact (adjoinInverse B g).mul_mem ((adjoinInverse B g).mul_mem (le_adjoinInverse B g hz) (le_adjoinInverse B g ht)) (inv_mem_adjoinInverse B g)

theorem exists_pow_mul_mem_of_mem_adjoinInverse (B : Subalgebra k E) {g : E} (hgB : g ∈ B) (hg0 : g ≠ 0) {z : E} (hz : z ∈ adjoinInverse B g) :
    ∃ M : ℕ, g ^ M * z ∈ B := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · refine ⟨1, ?_⟩
      rw [Set.mem_singleton_iff.1 hx, pow_one, mul_inv_cancel₀ hg0]; exact B.one_mem
  | algebraMap r => exact ⟨0, by simpa using B.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e : g ^ (a + b) * (x + y) = g ^ b * (g ^ a * x) + g ^ a * (g ^ b * y) := by ring
    rw [e]; exact B.add_mem (B.mul_mem (B.pow_mem hgB _) ha) (B.mul_mem (B.pow_mem hgB _) hb)
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    have e : g ^ (a + b) * (x * y) = (g ^ a * x) * (g ^ b * y) := by ring
    rw [e]; exact B.mul_mem ha hb

theorem derivation_mem_of_mem_adjoin (D : Derivation k E E) (C : Subalgebra k E) {T : Set E} (hT : ∀ x ∈ T, x ∈ C)
    (hD : ∀ x ∈ T, D x ∈ C) {z : E} (hz : z ∈ Algebra.adjoin k T) : D z ∈ C := by
  have hle : Algebra.adjoin k T ≤ C := Algebra.adjoin_le hT
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => rw [Derivation.map_algebraMap]; exact C.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
  | mul x y h1 h2 hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact C.add_mem (C.mul_mem (hle h1) hy) (C.mul_mem (hle h2) hx)

theorem Ash_moduleFinite (hG : IsGradedStandard S) :
    @Module.Finite S.affineRing (normalizationInParams S) _ _ (Subalgebra.inclusion (A_le_Ash hG.toIsStandardRings)).toRingHom.toAlgebra.toModule := by
  classical
  have hS := hG.toIsStandardRings
  haveI := hS.charZero
  haveI : IsIntegrallyClosed S.affineRing := hG.A_normal
  haveI : Algebra.FiniteType k S.affineRing := (Subalgebra.fg_iff_finiteType _).1 hS.affineRing_fg
  haveI : IsNoetherianRing S.affineRing := Algebra.FiniteType.isNoetherianRing k S.affineRing
  have hAK : S.affineRing ≤ S.functionField.toSubalgebra := fun x hx => hS.affineRing_le hx
  let K := S.functionField
  letI algAK : Algebra S.affineRing K := (Subalgebra.inclusion hAK).toRingHom.toAlgebra
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : FaithfulSMul S.affineRing K :=
    (faithfulSMul_iff_algebraMap_injective S.affineRing K).2 (Subalgebra.inclusion_injective hAK)
  haveI : IsFractionRing S.affineRing K := by
    refine IsFractionRing.of_field S.affineRing K fun z => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hS.affineRing_fraction z z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  let L := IntermediateField.adjoin K (Set.range S.regularParams)
  have hsint : ∀ x ∈ Set.range S.regularParams, IsIntegral K x := fun x _ => (hS.isAlgebraic.isAlgebraic x).isIntegral
  haveI : Finite (Set.range S.regularParams) := (Set.finite_range S.regularParams).to_subtype
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hsint
  letI algAL : Algebra S.affineRing L := ((algebraMap K L).comp (algebraMap S.affineRing K)).toAlgebra
  haveI : IsScalarTower S.affineRing K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI algAs : Algebra S.affineRing (normalizationInParams S) := (Subalgebra.inclusion (A_le_Ash hS)).toRingHom.toAlgebra
  have hL : ∀ x ∈ normalizationInParams S, x ∈ L := fun x hx => (mem_Ash.1 hx).2
  letI algsL : Algebra (normalizationInParams S) L :=
    { smul := fun a b => ⟨(a : E), hL _ a.2⟩ * b
      algebraMap := { toFun := fun a => ⟨(a : E), hL _ a.2⟩
                      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  haveI : IsScalarTower S.affineRing (normalizationInParams S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jL : L →ₐ[S.affineRing] E :=
    { (IntermediateField.val L).toRingHom with commutes' := fun _ => rfl }
  haveI : IsIntegralClosure (normalizationInParams S) S.affineRing L := by
    refine ⟨by intro a b h; exact Subtype.ext (congrArg (fun z : L => (z : E)) h), fun {x} => ?_⟩
    constructor
    · intro hx
      have hxE : IsIntegral S.affineRing (x : E) := by
        have := hx.map jL; exact this
      exact ⟨⟨x, mem_Ash.2 ⟨hxE, x.2⟩⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact (isIntegral_algHom_iff jL (fun a b h => Subtype.ext h)).1 (mem_Ash.1 y.2).1
  exact IsIntegralClosure.finite S.affineRing K L (normalizationInParams S)

theorem Ash_finiteType (hG : IsGradedStandard S) : Algebra.FiniteType k (normalizationInParams S) := by
  letI : Algebra S.affineRing (normalizationInParams S) := (Subalgebra.inclusion (A_le_Ash hG.toIsStandardRings)).toRingHom.toAlgebra
  haveI := Ash_moduleFinite hG
  haveI : IsScalarTower k S.affineRing (normalizationInParams S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k S.affineRing := (Subalgebra.fg_iff_finiteType _).1 hG.toIsStandardRings.affineRing_fg
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k S.affineRing) inferInstance

theorem Ash_fg (hG : IsGradedStandard S) : (normalizationInParams S).FG := (Subalgebra.fg_iff_finiteType _).2 (Ash_finiteType hG)

theorem Ash_isNoetherianRing (hG : IsGradedStandard S) : IsNoetherianRing (normalizationInParams S) :=
  haveI := Ash_finiteType hG
  Algebra.FiniteType.isNoetherianRing k (normalizationInParams S)

theorem derivation_eq_zero_of_forall_mem_A (hS : S.IsStandardRings) (D : Derivation k E E) (h : ∀ a ∈ S.affineRing, D a = 0) : D = 0 := by
  haveI := hS.charZero
  haveI : CharZero S.functionField := charZero_of_injective_algebraMap (algebraMap k S.functionField).injective
  ext z
  refine Curves.Local.ThickTowers.derivation_eq_zero_of_isAlgebraic_of_kills_field (E := S.functionField) D (fun c => ?_) (hS.isAlgebraic.isAlgebraic z)
  obtain ⟨a, ha, b, hb, hb0, he⟩ := hS.affineRing_fraction c c.2
  show D (c : E) = 0
  rw [he, Derivation.leibniz_div, h a ha, h b hb]; simp

end Foliation.AllRanks.Local.TerminalCase
