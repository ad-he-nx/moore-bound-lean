module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk160 : stripCertificateChunkCheck30 3 stripCertificate3 40960 = true := by
  decide +kernel

theorem stripCertificate3_chunk161 : stripCertificateChunkCheck30 3 stripCertificate3 41216 = true := by
  decide +kernel

theorem stripCertificate3_chunk162 : stripCertificateChunkCheck30 3 stripCertificate3 41472 = true := by
  decide +kernel

theorem stripCertificate3_chunk163 : stripCertificateChunkCheck30 3 stripCertificate3 41728 = true := by
  decide +kernel

theorem stripCertificate3_chunk164 : stripCertificateChunkCheck30 3 stripCertificate3 41984 = true := by
  decide +kernel

theorem stripCertificate3_chunk165 : stripCertificateChunkCheck30 3 stripCertificate3 42240 = true := by
  decide +kernel

theorem stripCertificate3_chunk166 : stripCertificateChunkCheck30 3 stripCertificate3 42496 = true := by
  decide +kernel

theorem stripCertificate3_chunk167 : stripCertificateChunkCheck30 3 stripCertificate3 42752 = true := by
  decide +kernel

end HalvingLines
