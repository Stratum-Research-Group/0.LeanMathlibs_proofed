import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.StalkUnits
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.RegularQuotients
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.linearIndependent_cotangent_of_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m) :
    ∃ hm : ∀ i, z i ∈ maximalIdeal R,
      LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨z i, hm i⟩) := by
  have hm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨hm, linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_⟩
  · let f : Fin m → maximalIdeal R := fun i => ⟨z i, hm i⟩
    have hs : Submodule.span R (Set.range f) = ⊤ := by
      apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hz
    have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (R := R) (s := Set.range f)).2 hs
    rw [← Set.range_comp] at h2
    exact h2.ge
  · have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R, hdim] at h1
    simp only [Fintype.card_fin]
    exact_mod_cast h1.symm

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.isPrime_span_singleton_of_linearIndependent_cotangent {R : Type*} [CommRing R] [IsRegularLocalRing R] (a : R) (ha : a ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun _ : Unit => (maximalIdeal R).toCotangent ⟨a, ha⟩)) :
    (Ideal.span {a}).IsPrime := by
  obtain ⟨_, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (fun _ : Unit => a) (fun _ => ha) hli
  have hd : IsDomain (R ⧸ Ideal.span (Set.range fun _ : Unit => a)) :=
    _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have e : Ideal.span (Set.range fun _ : Unit => a) = Ideal.span {a} := by rw [Set.range_const]
  rw [← e, ← Ideal.Quotient.isDomain_iff_prime]
  exact hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.stratum_regular_quotient (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.StratumRegularQuotient.{u} p := by
  classical
  intro s X x hx
  obtain ⟨-, -, -, -, -, hpπ, -, -, -, hunion, hgood⟩ := X.crs
  obtain ⟨hreg, m, z, hzspan, hdim, ⟨σ, hσ, hB⟩, -⟩ := hgood x hx
  obtain ⟨hm, hli⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.linearIndependent_cotangent_of_span_eq_maximalIdeal z hzspan hdim
  let r : {n : Fin s // x ∈ X.B n} → X.V.presheaf.stalk x := fun n => z (σ n)
  have hr : ∀ n, r n ∈ maximalIdeal _ := fun n => hm (σ n)
  have hrli : LinearIndependent (ResidueField _)
      (fun n => (maximalIdeal (X.V.presheaf.stalk x)).toCotangent ⟨r n, hr n⟩) := hli.comp σ hσ
  obtain ⟨_, hRreg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent r hr hrli
  have hprime : ∀ n, (Ideal.span {r n}).IsPrime := fun n =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.isPrime_span_singleton_of_linearIndependent_cotangent (r n) (hr n) (hli.comp (fun _ : Unit => σ n) (Function.injective_of_subsingleton _))
  have hle : ∀ n, Ideal.span {r n} ≤ Ideal.span (Set.range r) := fun n =>
    Ideal.span_le.2 (by rintro _ rfl; exact Ideal.subset_span ⟨n, rfl⟩)
  have key : ∀ (n : {n : Fin s // x ∈ X.B n}) (a : X.V.presheaf.stalk x),
      (∀ (x' : X.V) (h : x' ⤳ x), x' ∈ X.B n.1 → ¬ IsUnit (X.V.presheaf.stalkSpecializes h a)) →
        a ∈ Ideal.span (Set.range r) := by
    intro n a ha
    have := hprime n
    by_contra haI
    have haq : a ∉ Ideal.span {r n} := fun h => haI (hle n h)
    obtain ⟨x', h, hiff⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.exists_specializes_isUnit_iff_notMem X.V x (Ideal.span {r n})
    have hzq : ¬ IsUnit (X.V.presheaf.stalkSpecializes h (r n)) := by
      rw [hiff, not_not]; exact Ideal.subset_span rfl
    have hx' : x' ∈ X.B n.1 := (hB n x' h).2 hzq
    exact ha x' h hx' ((hiff a).2 haq)
  refine ⟨_ ⧸ Ideal.span (Set.range r), inferInstance, hRreg, Ideal.Quotient.mk _,
    Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · rw [Ideal.mk_ker]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨n, rfl⟩
      exact Ideal.subset_span ⟨n.1, n.2, fun x' h hx' => (hB n x' h).1 hx'⟩
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.columnIdeal, Ideal.span_le]
      rintro a ⟨n, hn, ha⟩
      exact key ⟨n, hn⟩ a ha
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span (Set.range r))), Ideal.Quotient.eq_zero_iff_mem]
    have hxU : x ∈ ⋃ n, X.B n := by rw [hunion]; exact hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxU
    refine key ⟨n, hn⟩ _ fun x' h hx' => ?_
    have hsupp : x' ∈ (X.π.support : Set X.V) := by rw [← hunion]; exact Set.mem_iUnion.2 ⟨n, hx'⟩
    have e : X.V.presheaf.stalkSpecializes h ((p : ℕ) : X.V.presheaf.stalk x) =
        ((p : ℕ) : X.V.presheaf.stalk x') := map_natCast _ p
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.natCast_not_isUnit_stalk_of_mem_support X.V X.π p hpπ x' hsupp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularStrata.RegularQuotients
