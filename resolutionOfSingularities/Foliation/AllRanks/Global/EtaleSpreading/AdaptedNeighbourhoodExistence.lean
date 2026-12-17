import Foliation.AllRanks.Global.EtaleSpreading.EmptyDataAdapted
import Foliation.AllRanks.Global.EtaleSpreading.RelativeBridgeAlgebra

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

def RootsIntegralAt (K : IntermediateField k E) (R : Subalgebra k K) {r' : ℕ} (n : Fin r' → E) (m : ℕ) : Prop :=
  ∀ i, n i ∈ kummerNormalization K (Statement.mapToExtension K R) n m

def NormalisationGoodAt (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (R : Subalgebra k K) {r' : ℕ}
    (n : Fin r' → E) (m : ℕ) : Prop :=
  ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) n m), M.IsMaximal →
    ∃ _ : IsRegularLocalRing (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M),
      ∃ nb : {i : Fin r' // (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M} → Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M,
        (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt K F (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M) nb

def CentreIsRootZerosAt (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K) (R : Subalgebra k K) {r' : ℕ}
    (n : Fin r' → E) (m : ℕ) : Prop :=
  ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) n m), M.IsMaximal →
    ((∃ i, (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M) ↔ (1 : K) ∉ pullback X π R)

def RootDivisorsConjugateOn (K : IntermediateField k E) (V : Model k K) {r' : ℕ} (n : Fin r' → E) (m : ℕ) : Prop :=
  ∀ i, ∀ R₁ ∈ V, ∀ R₂ ∈ V, ∀ P₁ : Ideal (kummerNormalization K (Statement.mapToExtension K R₁) n m), ∀ P₂ : Ideal (kummerNormalization K (Statement.mapToExtension K R₂) n m),
    P₁.IsPrime → P₂.IsPrime → P₁.height = 1 → P₂.height = 1 →
    (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₁) n m) P₁ → (n i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₂) n m) P₂ →
    ∃ σ : E ≃ₐ[K] E, (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₁) n m) P₁).map ((σ : E →ₐ[K] E).restrictScalars k) =
      Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R₂) n m) P₂

theorem isAdapted_iff_clauses (V : Model k K) {r' : ℕ} (n : Fin r' → E) (m : ℕ) :
    IsAdaptedToKummerRoots K F X π V n m ↔ (∀ R ∈ V, RootsIntegralAt K R n m) ∧ (∀ R ∈ V, NormalisationGoodAt K F R n m) ∧
      (∀ R ∈ V, CentreIsRootZerosAt K X π R n m) ∧ RootDivisorsConjugateOn K V n m := Iff.rfl

theorem rootDivisorsConjugateOn_mono {V N : Model k K} {r' : ℕ} {n : Fin r' → E} {m : ℕ} (h : RootDivisorsConjugateOn K V n m) (hN : N ⊆ V) :
    RootDivisorsConjugateOn K N n m :=
  fun i R₁ h₁ R₂ h₂ => h i R₁ (hN h₁) R₂ (hN h₂)

variable (K F X π)

def NormalisationGoodSpreads : Prop :=
  FoliationSetting K F X π → ∀ P : StrongVGPoint K F X π, ∃ N, IsOpenSubspace N P.model ∧ P.point ∈ N ∧ ∀ R ∈ N, NormalisationGoodAt K F R P.roots P.rootDegree

def CentreIsRootZerosSpreads : Prop :=
  FoliationSetting K F X π → ∀ P : StrongVGPoint K F X π, ∃ N, IsOpenSubspace N P.model ∧ P.point ∈ N ∧ ∀ R ∈ N, CentreIsRootZerosAt K X π R P.roots P.rootDegree

def RootDivisorsConjugateSpreads : Prop :=
  FoliationSetting K F X π → ∀ P : StrongVGPoint K F X π, ∃ N, IsOpenSubspace N P.model ∧ P.point ∈ N ∧ RootDivisorsConjugateOn K N P.roots P.rootDegree

variable {K F X π}

theorem rootsIntegralAt_spreads (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) :
    ∃ N, IsOpenSubspace N P.model ∧ P.point ∈ N ∧ ∀ R ∈ N, RootsIntegralAt K R P.roots P.rootDegree := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, P.roots i ^ P.rootDegree = toEFamily P.equations i := fun i => P.isStronglyVeryGood_roots.1.1.2.2.1 i
  have hGy : ∀ i, P.equations i ∈ P.point := by
    intro i
    obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.mp (P.isStronglyVeryGood_roots.1.1.2.1 i)
    have : c = P.equations i := Subtype.ext hce
    exact this ▸ hc
  obtain ⟨A, hA, hyA, hAW⟩ := (ChartProperties.normalVarietyProperties k).pt P.isNormalVariety P.point_mem
  obtain ⟨f, hfA, hfu, hT⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hyA (Set.finite_range P.equations)
    (by rintro _ ⟨i, rfl⟩; exact hGy i)
  obtain ⟨hch, hsp⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hfu.2.1
  have hsub : spec (away A f) ⊆ P.model := by
    rw [hsp]; exact fun R hR => hAW hR.1
  refine ⟨spec (away A f), ⟨hsub, fun R hR => ⟨away A f, hch, hR, subset_rfl⟩⟩, ?_, ?_⟩
  · rw [hsp]; exact ⟨hyA, hfu⟩
  · intro R hR i
    obtain ⟨p, -, rfl⟩ := hR
    have hle : away A f ≤ Desingularization.LogRegularModels.localizationAt (away A f) p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hGR : P.equations i ∈ Desingularization.LogRegularModels.localizationAt (away A f) p := hle (hT ⟨i, rfl⟩)
    have hpow : P.roots i ^ P.rootDegree ∈ Statement.mapToExtension K (Desingularization.LogRegularModels.localizationAt (away A f) p) := by
      rw [hGn]; exact Subalgebra.mem_map.mpr ⟨P.equations i, hGR, rfl⟩
    exact ⟨isIntegral_of_pow_mem hm hpow, Local.Uniformization.n_mem_kprime K P.roots P.rootDegree i⟩

theorem exists_adaptedNbhd_of_clausesNear (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π)
    {N₂ N₃ N₄ : Model k K} (h₂ : IsOpenSubspace N₂ P.model ∧ P.point ∈ N₂ ∧ ∀ R ∈ N₂, NormalisationGoodAt K F R P.roots P.rootDegree)
    (h₃ : IsOpenSubspace N₃ P.model ∧ P.point ∈ N₃ ∧ ∀ R ∈ N₃, CentreIsRootZerosAt K X π R P.roots P.rootDegree)
    (h₄ : IsOpenSubspace N₄ P.model ∧ P.point ∈ N₄ ∧ RootDivisorsConjugateOn K N₄ P.roots P.rootDegree) : ∃ V, IsAdaptedNbhd P V := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨N₁, ho₁, hy₁, h₁⟩ := rootsIntegralAt_spreads hS P
  refine ⟨N₁ ∩ N₂ ∩ N₃ ∩ N₄, ?_, ⟨⟨⟨hy₁, h₂.2.1⟩, h₃.2.1⟩, h₄.2.1⟩, ?_⟩
  · exact (ChartProperties.normalVarietyProperties k).inter ((ChartProperties.normalVarietyProperties k).inter ((ChartProperties.normalVarietyProperties k).inter ho₁ h₂.1) h₃.1) h₄.1
  · exact ⟨fun R hR => h₁ R hR.1.1.1, fun R hR => h₂.2.2 R hR.1.1.2, fun R hR => h₃.2.2 R hR.1.2,
      rootDivisorsConjugateOn_mono h₄.2.2 (fun R hR => hR.2)⟩

variable (K F X π)

theorem adaptedNeighbourhoodExists_of_clausesSpread (h₂ : NormalisationGoodSpreads K F X π) (h₃ : CentreIsRootZerosSpreads K F X π) (h₄ : RootDivisorsConjugateSpreads K F X π) :
    AdaptedNbhdExists K F X π := by
  apply adaptedNeighbourhoodExists_of_exists
  intro hS P
  obtain ⟨N₂, a₂⟩ := h₂ hS P
  obtain ⟨N₃, a₃⟩ := h₃ hS P
  obtain ⟨N₄, a₄⟩ := h₄ hS P
  exact exists_adaptedNbhd_of_clausesNear hS P a₂ a₃ a₄

end Foliation.AllRanks.Global.EtaleSpreading
