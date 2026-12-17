import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumns
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_maximalIdeal_of_vanishesOnColumn {V : Scheme.{u}} {ι : Type} {B : ι → Set V} {x : V} {m : ι} (hm : x ∈ B m)
    {a : V.presheaf.stalk x} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x m a) : a ∈ maximalIdeal (V.presheaf.stalk x) := by
  have := h x (specializes_refl x) hm
  rw [TopCat.Presheaf.stalkSpecializes_refl] at this
  exact this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal_le_maximalIdeal (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal V B x ≤ maximalIdeal (V.presheaf.stalk x) := by
  refine Ideal.span_le.2 ?_
  rintro a ⟨m, hm, ha⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_maximalIdeal_of_vanishesOnColumn hm ha

section

variable {A R : Type*} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.isLocalHom_of_surjective (π : A →+* R) (hπ : Function.Surjective π) (hk : RingHom.ker π ≤ maximalIdeal A) :
    IsLocalHom π := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  obtain ⟨b, hb⟩ := hπ (ha.unit⁻¹ : Rˣ)
  have h1 : a * b - 1 ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_mul, hb, map_one]
    simp
  have h2 : a * b ∈ maximalIdeal A := Ideal.mul_mem_right _ _ ((mem_maximalIdeal a).2 hna)
  have h3 := Ideal.sub_mem _ h2 (hk h1)
  rw [sub_sub_cancel] at h3
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h3)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.map_maximalIdeal_of_surjective (π : A →+* R) [IsLocalHom π] (hπ : Function.Surjective π) :
    (maximalIdeal A).map π = maximalIdeal R := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit π a ha) fun y hy => ?_
  obtain ⟨b, rfl⟩ := hπ y
  refine Ideal.mem_map_of_mem _ ?_
  by_contra hb
  exact (notMem_maximalIdeal.2 ((notMem_maximalIdeal.1 hb).map π)) hy

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_sq_sup_ker_of_map_mem_sq (π : A →+* R) [IsLocalHom π] (hπ : Function.Surjective π) {z : A}
    (hz : π z ∈ maximalIdeal R ^ 2) : z ∈ maximalIdeal A ^ 2 ⊔ RingHom.ker π := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.map_maximalIdeal_of_surjective π hπ, ← Ideal.map_pow] at hz
  obtain ⟨w, hw, hwz⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 hz
  have hk : z - w ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_sub, hwz, sub_self]
  have : z = w + (z - w) := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hw) (Ideal.mem_sup_right hk)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.independent_columns_of_cohen_of_stratum_regular {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.CohenLinearIndependence.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.StratumRegularQuotient.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumnsEmbedding.{u} p := by
  intro s X x hx
  obtain ⟨R, _, hR, π, hπ, hker, hp⟩ := hS s X x hx
  obtain ⟨K, hK, n, ψ, hψ, hlin⟩ := hC R hp
  have hπl : IsLocalHom π := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.isLocalHom_of_surjective π hπ (hker ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal_le_maximalIdeal X.V X.B x)
  refine ⟨K, hK, n, ψ.comp π, inferInstance, ?_, ?_⟩
  · intro m hm a ha
    have : a ∈ RingHom.ker π := by
      rw [hker]
      exact Ideal.subset_span ⟨m, hm, ha⟩
    rw [RingHom.comp_apply, RingHom.mem_ker.1 this, map_zero]
  · intro c a ham hind
    refine hlin c (fun i => π (a i)) (fun i => map_nonunit π _ (ham i)) fun s' hs' i => ?_
    choose s hs using fun i => hπ (s' i)
    have hz : π (∑ i, s i * a i) ∈ maximalIdeal R ^ 2 := by
      simpa [map_sum, map_mul, hs] using hs'
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.mem_sq_sup_ker_of_map_mem_sq π hπ hz
    rw [hker] at this
    rw [← hs i]
    exact map_nonunit π _ (hind s this i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.IndependentColumns
