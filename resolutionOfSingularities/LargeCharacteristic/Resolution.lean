import LargeCharacteristic.Principalisation

universe u

namespace LargeCharacteristic

theorem resolutionAllFieldsLargeCharacteristic : ResolutionAllFieldsLargeCharacteristic.{u} :=
  resolutionAllFieldsLargeCharacteristic_of_principalisation
    principalisationAllFieldsLargeCharacteristic

end LargeCharacteristic
