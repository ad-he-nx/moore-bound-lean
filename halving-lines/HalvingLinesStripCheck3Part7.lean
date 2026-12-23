module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk56 : stripCertificateChunkCheck30 3 stripCertificate3 14336 = true := by
  decide +kernel

theorem stripCertificate3_chunk57 : stripCertificateChunkCheck30 3 stripCertificate3 14592 = true := by
  decide +kernel

theorem stripCertificate3_chunk58 : stripCertificateChunkCheck30 3 stripCertificate3 14848 = true := by
  decide +kernel

theorem stripCertificate3_chunk59 : stripCertificateChunkCheck30 3 stripCertificate3 15104 = true := by
  decide +kernel

theorem stripCertificate3_chunk60 : stripCertificateChunkCheck30 3 stripCertificate3 15360 = true := by
  decide +kernel

theorem stripCertificate3_chunk61 : stripCertificateChunkCheck30 3 stripCertificate3 15616 = true := by
  decide +kernel

theorem stripCertificate3_chunk62 : stripCertificateChunkCheck30 3 stripCertificate3 15872 = true := by
  decide +kernel

theorem stripCertificate3_chunk63 : stripCertificateChunkCheck30 3 stripCertificate3 16128 = true := by
  decide +kernel

end HalvingLines
