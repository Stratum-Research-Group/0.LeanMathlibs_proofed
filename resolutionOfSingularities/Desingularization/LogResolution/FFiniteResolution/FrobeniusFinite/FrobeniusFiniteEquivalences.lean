import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
namespace Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite

universe u

section
variable (k : Type u) [Field k]

theorem frobeniusFinite_iff_isFFinite (p : ℕ) [Fact p.Prime] [CharP k p] : Desingularization.LogResolution.FrobeniusFinite k ↔ Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p :=
  Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius k p

theorem frobeniusFinite_of_isFFinite (p : ℕ) [Fact p.Prime] [CharP k p] (h : Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p) : Desingularization.LogResolution.FrobeniusFinite k :=
  (frobeniusFinite_iff_isFFinite k p).2 h

theorem isFFinite_of_frobeniusFinite (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] : Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p :=
  (frobeniusFinite_iff_isFFinite k p).1 inferInstance

theorem fFiniteCharPos_of_isFFinite (p : ℕ) [Fact p.Prime] [CharP k p] (h : Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p) : Desingularization.LogResolution.FFiniteCharPos k :=
  have : Desingularization.LogResolution.FrobeniusFinite k := frobeniusFinite_of_isFFinite k p h
  Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite k p

theorem fFiniteCharPos_iff_isFFinite (p : ℕ) [Fact p.Prime] [CharP k p] : Desingularization.LogResolution.FFiniteCharPos k ↔ Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p :=
  ⟨fun h => have : Desingularization.LogResolution.FrobeniusFinite k := h.toFrobeniusFinite; isFFinite_of_frobeniusFinite k p, fFiniteCharPos_of_isFFinite k p⟩

theorem exists_isFFinite_of_fFiniteCharPos [h : Desingularization.LogResolution.FFiniteCharPos k] :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ _ : CharP k p, Desingularization.LogResolution.ThickLocalUniformization.IsFFinite k p := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k h.pos
  have : Fact (ringExpChar k).Prime := ⟨hp⟩
  exact ⟨ringExpChar k, this, hc, isFFinite_of_frobeniusFinite k (ringExpChar k)⟩

end

end Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite
