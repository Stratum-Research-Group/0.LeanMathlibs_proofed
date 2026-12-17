import Foliation.AllRanks.Global.Assembly.ChartGaloisGroup
import Foliation.AllRanks.Global.Assembly.ChartGlueStatements
import Foliation.Curves.GaloisCharts.CoarseSpaceGaloisInvariants
import Foliation.Algebra.NoetherInvariants

open Foliation.Statement.CompleteModels

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def _root_.Foliation.AllRanks.Global.Assembly.chartGaloisGroup.ofAlgEquiv (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B) (σ : E ≃ₐ[K] E) : chartGaloisGroup K B hB :=
  ⟨restrictAlgEquivHom K B hB σ, σ, rfl⟩

theorem mem_of_forall_algEquiv_fixed [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (x : E) (h : ∀ σ : E ≃ₐ[K] E, σ x = x) : x ∈ K := by
  haveI := isGalois_of_isAlgClosed_of_isAlgebraic K hK
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := E) x).2 h
  have h1 : algebraMap K E a = (a : E) := rfl
  rw [← ha, h1]
  exact a.2

noncomputable def orbitNorm (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B)
    [Fintype (chartGaloisGroup K B hB)] (c : B) : B :=
  ∏ g : chartGaloisGroup K B hB, (g : B ≃ₐ[k] B) c

theorem orbitNorm_fixed (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B)
    [Fintype (chartGaloisGroup K B hB)] (c : B) (σ : E ≃ₐ[K] E) :
    σ ((orbitNorm K B hB c : B) : E) = ((orbitNorm K B hB c : B) : E) := by
  unfold orbitNorm
  rw [SubmonoidClass.coe_finsetProd, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft (Foliation.AllRanks.Global.Assembly.chartGaloisGroup.ofAlgEquiv K B hB σ)) _ _ (fun g => rfl)

theorem orbitNorm_mem_intermediateField [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (B : Subalgebra k E)
    (hB : IsAutomorphismStable K B) (hK : Algebra.IsAlgebraic K E) [Fintype (chartGaloisGroup K B hB)] (c : B) :
    ((orbitNorm K B hB c : B) : E) ∈ K :=
  mem_of_forall_algEquiv_fixed K hK _ (fun σ => orbitNorm_fixed K B hB c σ)

theorem orbitNorm_mul_mem (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B)
    [Fintype (chartGaloisGroup K B hB)] (c : B) (x : E) (hcx : (c : E) * x ∈ B) :
    ((orbitNorm K B hB c : B) : E) * x ∈ B := by
  classical
  unfold orbitNorm
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : chartGaloisGroup K B hB)), Subalgebra.coe_mul, mul_assoc]
  exact mul_mem (Subtype.prop _) hcx

theorem orbitNorm_ne_zero (K : IntermediateField k E) (B : Subalgebra k E) (hB : IsAutomorphismStable K B)
    [Fintype (chartGaloisGroup K B hB)] (c : B) (hc : (c : E) ≠ 0) : ((orbitNorm K B hB c : B) : E) ≠ 0 := by
  unfold orbitNorm
  rw [SubmonoidClass.coe_finsetProd]
  refine Finset.prod_ne_zero_iff.2 (fun g _ h => hc ?_)
  have h1 : (g : B ≃ₐ[k] B) c = 0 := Subtype.ext h
  have h2 : c = 0 := by
    have := congrArg (g : B ≃ₐ[k] B).symm h1
    simpa using this
  rw [h2]
  rfl

theorem locSet_interSubfield_eq_of_stable [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) (B : Subalgebra k E)
    (hB : IsAutomorphismStable K B) (hK : Algebra.IsAlgebraic K E) [Fintype (chartGaloisGroup K B hB)] (Q : Ideal B) (hQ : Q.IsPrime)
    (x : K) :
    ((x : K) : E) ∈ localizationSet k B Q ↔ x ∈ localizationSet k (interSubfield K B) (Q.comap (intersectionInclusion K B)) := by
  constructor
  · rintro ⟨a, b, hb, hx⟩
    have hb0 : (b : E) ≠ 0 := Curves.GaloisCharts.coe_ne_zero_of_notMem hb
    let I : Ideal B :=
      { carrier := {c | (c : E) * ((x : K) : E) ∈ B}
        add_mem' := fun {c d} hc hd => by
          show ((c + d : B) : E) * _ ∈ B
          rw [Subalgebra.coe_add, add_mul]; exact add_mem hc hd
        zero_mem' := by show ((0 : B) : E) * _ ∈ B; simp
        smul_mem' := fun c d hd => by
          show ((c * d : B) : E) * _ ∈ B
          rw [Subalgebra.coe_mul, mul_assoc]; exact mul_mem c.2 hd }
    have hbI : b ∈ I := by
      show (b : E) * _ ∈ B
      rw [hx, mul_div_cancel₀ _ hb0]; exact a.2
    let f : chartGaloisGroup K B hB → Ideal B := fun g => Q.comap (g : B ≃ₐ[k] B).toAlgHom.toRingHom
    have hnot : ¬ ((I : Set B) ⊆ ⋃ g ∈ ((Finset.univ : Finset (chartGaloisGroup K B hB)) : Set (chartGaloisGroup K B hB)), f g) := by
      rw [Ideal.subset_union_prime 1 1 (fun g _ _ _ => Ideal.comap_isPrime _ _)]
      rintro ⟨g, -, hg⟩
      obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
      let c : B := (g : B ≃ₐ[k] B).symm b
      have h2 : (g : B ≃ₐ[k] B) c = b := (g : B ≃ₐ[k] B).apply_symm_apply b
      have hc : (c : E) = σ.symm (b : E) := by
        have h1 : σ (c : E) = b := by rw [← hσ c, h2]
        rw [← h1, σ.symm_apply_apply]
      have hcI : c ∈ I := by
        show (c : E) * ((x : K) : E) ∈ B
        have h3 : σ.symm ((b : E) * ((x : K) : E)) = σ.symm (b : E) * ((x : K) : E) := by
          rw [map_mul]
          congr 1
          exact σ.symm.commutes x
        rw [hc, ← h3]
        exact hB σ.symm _ hbI
      have h4 := hg hcI
      apply hb
      rw [← h2]
      exact h4
    obtain ⟨c, hcI, hcU⟩ := Set.not_subset.1 hnot
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists] at hcU
    have hcQ : ∀ g : chartGaloisGroup K B hB, (g : B ≃ₐ[k] B) c ∉ Q := fun g h => hcU g h
    have hNQ : orbitNorm K B hB c ∉ Q := by
      intro h
      unfold orbitNorm at h
      rw [hQ.prod_mem_iff] at h
      obtain ⟨g, -, hg⟩ := h
      exact hcQ g hg
    have hNK := orbitNorm_mem_intermediateField K B hB hK c
    have hNxB : ((orbitNorm K B hB c : B) : E) * ((x : K) : E) ∈ B := orbitNorm_mul_mem K B hB c _ hcI
    have hNx : ((orbitNorm K B hB c : B) : E) * ((x : K) : E) ∈ K := K.mul_mem hNK x.2
    have hN0 : ((orbitNorm K B hB c : B) : E) ≠ 0 := fun h =>
      hNQ (by rw [show orbitNorm K B hB c = 0 from Subtype.ext h]; exact Q.zero_mem)
    refine ⟨⟨⟨_, hNx⟩, hNxB⟩, ⟨⟨_, hNK⟩, (orbitNorm K B hB c).2⟩, ?_, ?_⟩
    · show intersectionInclusion K B _ ∉ Q
      have h5 : intersectionInclusion K B ⟨⟨_, hNK⟩, (orbitNorm K B hB c).2⟩ = orbitNorm K B hB c := Subtype.ext rfl
      rw [h5]; exact hNQ
    · apply Subtype.ext
      show ((x : K) : E) = (((orbitNorm K B hB c : B) : E) * ((x : K) : E)) / ((orbitNorm K B hB c : B) : E)
      exact (mul_div_cancel_left₀ _ hN0).symm
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨intersectionInclusion K B a, intersectionInclusion K B b, hb, ?_⟩
    exact map_div₀ K.val _ _

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem interSubfield_fg_localRings_of_galoisStable : KummerDescendedPieceProperties.{u} := by
  intro k E _ _ _ _ _ _ K L hK hKL hKum B hBfg hBL hBfr hB
  classical
  haveI : Finite (chartGaloisGroup K B hB) := finite_chartGaloisGroup K L hKum B hBL hB
  letI : Fintype (chartGaloisGroup K B hB) := Fintype.ofFinite _
  letI := chartGaloisGroupAction K B hB
  haveI := chartGaloisGroup_smulCommClass K B hB
  have hfix : ∀ b : B, (∀ g : chartGaloisGroup K B hB, g • b = b) → (b : E) ∈ K := by
    intro b hb
    refine mem_of_forall_algEquiv_fixed K hK (b : E) (fun σ => ?_)
    have h := hb (Foliation.AllRanks.Global.Assembly.chartGaloisGroup.ofAlgEquiv K B hB σ)
    exact congrArg Subtype.val h
  refine ⟨?_, ?_, ?_⟩
  · have hN := (Algebra.noetherInvariantsFiniteType.{u, u, u} k B (chartGaloisGroup K B hB)
      ((Subalgebra.fg_iff_finiteType B).1 hBfg)).1
    let φ : interSubfield K B →ₐ[k] B :=
      { toRingHom := intersectionInclusion K B
        commutes' := fun c => Subtype.ext (by first | rfl | simp) }
    have hφ : Function.Injective φ := fun a b h => by
      have h' : ((φ a : B) : E) = ((φ b : B) : E) := congrArg (fun t : B => (t : E)) h
      exact Subtype.ext (Subtype.ext h')
    have hrange : φ.range = FixedPoints.subalgebra k B (chartGaloisGroup K B hB) := by
      ext b
      constructor
      · rintro ⟨c, rfl⟩
        show ∀ g : chartGaloisGroup K B hB, g • φ c = φ c
        intro g
        obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
        apply Subtype.ext
        show (((g : B ≃ₐ[k] B) (φ c) : B) : E) = ((φ c : B) : E)
        rw [hσ]
        exact σ.commutes (c : K)
      · intro hb
        exact ⟨⟨⟨_, hfix b hb⟩, b.2⟩, Subtype.ext rfl⟩
    let e : interSubfield K B ≃ₐ[k] FixedPoints.subalgebra k B (chartGaloisGroup K B hB) :=
      (AlgEquiv.ofInjective φ hφ).trans (Subalgebra.equivOfEq _ _ hrange)
    exact (Subalgebra.fg_iff_finiteType (interSubfield K B)).2 (Algebra.FiniteType.equiv hN e.symm)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hBfr ((x : K) : E) (hKL x.2)
    have hbx : (((⟨b, hb⟩ : B) : B) : E) * ((x : K) : E) ∈ B := by
      show b * ((x : K) : E) ∈ B
      rw [hx, mul_div_cancel₀ _ hb0]; exact ha
    have hNK := orbitNorm_mem_intermediateField K B hB hK ⟨b, hb⟩
    have hNxB := orbitNorm_mul_mem K B hB ⟨b, hb⟩ _ hbx
    have hN0 := orbitNorm_ne_zero K B hB ⟨b, hb⟩ hb0
    refine ⟨⟨_, K.mul_mem hNK x.2⟩, hNxB, ⟨_, hNK⟩, (orbitNorm K B hB ⟨b, hb⟩).2, ?_, ?_⟩
    · intro h
      apply hN0
      exact congrArg Subtype.val h
    · apply Subtype.ext
      show ((x : K) : E) = (((orbitNorm K B hB ⟨b, hb⟩ : B) : E) * ((x : K) : E)) / ((orbitNorm K B hB ⟨b, hb⟩ : B) : E)
      exact (mul_div_cancel_left₀ _ hN0).symm
  · intro Rr
    constructor
    · rintro ⟨P, hP, hRr⟩
      letI : Algebra (interSubfield K B) B := (intersectionInclusion K B).toAlgebra
      haveI : Algebra.IsInvariant (interSubfield K B) B (chartGaloisGroup K B hB) :=
        ⟨fun b hb => ⟨⟨⟨_, hfix b hb⟩, b.2⟩, Subtype.ext rfl⟩⟩
      haveI : Algebra.IsIntegral (interSubfield K B) B := Algebra.IsInvariant.isIntegral (interSubfield K B) B (chartGaloisGroup K B hB)
      have hker : (⊥ : Ideal B).comap (algebraMap (interSubfield K B) B) ≤ P := by
        intro c hc
        have h0 : algebraMap (interSubfield K B) B c = 0 := hc
        have h0' : ((algebraMap (interSubfield K B) B c : B) : E) = ((0 : B) : E) := congrArg (fun t : B => (t : E)) h0
        have : c = 0 := Subtype.ext (Subtype.ext h0')
        rw [this]; exact P.zero_mem
      haveI := hP
      obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hker
      refine ⟨Curves.GaloisCharts.localizationSubalgebra' B Q hQ, ⟨Q, hQ, rfl⟩, ?_⟩
      apply SetLike.coe_injective
      ext x
      rw [hRr]
      show x ∈ localizationSet k (interSubfield K B) P ↔ ((x : K) : E) ∈ localizationSet k B Q
      rw [locSet_interSubfield_eq_of_stable K B hB hK Q hQ x]
      have h6 : Q.comap (intersectionInclusion K B) = P := hQP
      rw [h6]
    · rintro ⟨O, ⟨Q, hQ, hO⟩, rfl⟩
      refine ⟨Q.comap (intersectionInclusion K B), Ideal.comap_isPrime _ _, ?_⟩
      ext x
      show ((x : K) : E) ∈ O ↔ _
      rw [← SetLike.mem_coe, hO, locSet_interSubfield_eq_of_stable K B hB hK Q hQ x]

end Foliation.AllRanks.Global.Assembly
