module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk32 : stripCertificateChunkCheck30 3 stripCertificate3 8192 = true := by
  decide +kernel

theorem stripCertificate3_chunk33 : stripCertificateChunkCheck30 3 stripCertificate3 8448 = true := by
  decide +kernel

theorem stripCertificate3_chunk34 : stripCertificateChunkCheck30 3 stripCertificate3 8704 = true := by
  decide +kernel

theorem stripCertificate3_chunk35 : stripCertificateChunkCheck30 3 stripCertificate3 8960 = true := by
  decide +kernel

theorem stripCertificate3_chunk36 : stripCertificateChunkCheck30 3 stripCertificate3 9216 = true := by
  decide +kernel

theorem stripCertificate3_chunk37 : stripCertificateChunkCheck30 3 stripCertificate3 9472 = true := by
  decide +kernel

theorem stripCertificate3_chunk38 : stripCertificateChunkCheck30 3 stripCertificate3 9728 = true := by
  decide +kernel

theorem stripCertificate3_chunk39 : stripCertificateChunkCheck30 3 stripCertificate3 9984 = true := by
  decide +kernel

end HalvingLines
