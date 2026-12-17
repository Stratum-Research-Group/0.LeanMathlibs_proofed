import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ValuationRingStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.StalkDescription
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra (T : Subalgebra k K) : Subalgebra (⊥ : Subalgebra k K) K :=
  { T.toSubring with algebraMap_mem' := fun c => (bot_le : (⊥ : Subalgebra k K) ≤ T) c.2 }

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra (T : Subalgebra (⊥ : Subalgebra k K) K) : Subalgebra k K :=
  { T.toSubring with
    algebraMap_mem' := fun c => T.algebraMap_mem (⟨algebraMap k K c, Algebra.mem_bot.2 ⟨c, rfl⟩⟩ : (⊥ : Subalgebra k K)) }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_ofBotSubalgebra (T : Subalgebra (⊥ : Subalgebra k K) K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra T) = T := by
  ext
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_toBotSubalgebra (T : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra T) = T := by
  ext
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_injective : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra : Subalgebra k K → Subalgebra (⊥ : Subalgebra k K) K) := by
  intro a b h
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_toBotSubalgebra a, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_toBotSubalgebra]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_adjoin (s : Set K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra (Algebra.adjoin k s) = Algebra.adjoin (⊥ : Subalgebra k K) s := by
  apply Subalgebra.toSubring_injective
  rw [Algebra.adjoin_eq_ring_closure,
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra (Algebra.adjoin k s)).toSubring = (Algebra.adjoin k s).toSubring from rfl,
    Algebra.adjoin_eq_ring_closure]
  congr 2
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨algebraMap k K c, Algebra.mem_bot.2 ⟨c, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hz
    exact ⟨c, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_normalize (T : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization T) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra T) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_adjoin]
  rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebraEquiv (A : Subalgebra k K) : A ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra A where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_locAt (A : Subalgebra k K) (p : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra A)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra A) p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (p.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebraEquiv A)) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_injective
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_ofBotSubalgebra]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_adjoin]
  congr 1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_mem_spec {A : Subalgebra k K} {R : Subalgebra (⊥ : Subalgebra k K) K} (h : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra A)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebraEquiv A), Ideal.comap_isPrime _ _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_locAt A p⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_mem_spec_of_mem_spec {N R : Subalgebra (⊥ : Subalgebra k K) K} (h : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec N) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra N) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_mem_spec (by rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_ofBotSubalgebra])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.chart_toBotSubalgebra {A : Subalgebra k K} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra A) := by
  obtain ⟨⟨s, hsA⟩, h2, h3⟩ := hA
  refine ⟨⟨s, ?_⟩, h2, h3⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_adjoin, hsA]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isNoetherianRing_botSubalgebra [IsNoetherianRing k] : IsNoetherianRing (⊥ : Subalgebra k K) :=
  isNoetherianRing_of_surjective k _ ((algebraMap k K).codRestrict (⊥ : Subalgebra k K)
    (fun c => Algebra.mem_bot.2 ⟨c, rfl⟩)) (by
      rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hz
      exact ⟨c, rfl⟩)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.normalized_blowup_stalks : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.NormalizedBlowupStalks.{u} := by
  intro k K _ _ _ _ S W I π hN V A ψ hA x hx
  haveI : IsNoetherianRing (⊥ : Subalgebra k K) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.isNoetherianRing_botSubalgebra
  obtain ⟨R, hR, R'', hR'', e, he⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.exists_stalk_equiv_normalizedBlowup_valuation_ring (⊥ : Subalgebra k K) K S W I π hN V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra A) ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.chart_toBotSubalgebra hA) x hx
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_mem_spec hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra R'', ?_, e, he⟩
  obtain ⟨R1, hR1, j, hj, hj0, N, hNeq, hspec, hdom⟩ := hR''
  rw [Set.mem_singleton_iff] at hR1
  subst hR1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra R1, rfl, j, hj, hj0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra N, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.ofBotSubalgebra_mem_spec_of_mem_spec hspec, hdom⟩
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_injective
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_ofBotSubalgebra, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_normalize, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.toBotSubalgebra_adjoin, hNeq]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.StalkDescription
