import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower

structure WindowData (p : ℕ) [Fact p.Prime] (s : ℕ) where
  V : Scheme.{u}
  str : V ⟶ Spec (CommRingCat.of (intLocalizationAtPrime.{u} p))
  π : V.IdealSheafData
  B : Fin s → Set V
  crs : IsColoredSncScheme p str π B
  Tm : V.IdealSheafData
  Tm_inv : IsLocallyPrincipalNonZeroDivisor Tm
  r0 : ℕ
  Tm_pow : ∀ U : V.affineOpens, Tm.ideal U ^ r0 = π.ideal U
  n : ℕ
  dim_le : ∀ x : V, ringKrullDim (V.presheaf.stalk x) ≤ n
  r0_ge : 2 * n + 1 ≤ r0

noncomputable abbrev tiltSpec (p : ℕ) (S : Type u) [CommRing S] : Scheme.{u} :=
  Spec (CommRingCat.of (S ⧸ Ideal.span {((p : ℕ) : S)}))

structure Tilt (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S] where
  Vb : Variety (ULiftZMod.{u} p)
  e : Vb.X ≅ tiltSpec p S

structure WindowConstants where
  D : ℕ
  m : ℕ
  A : Fin m → ℕ
  D' : ℕ
  s' : ℕ

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower
